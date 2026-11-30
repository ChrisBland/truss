//! Bounded state exploration of the SPSC protocol, independent of its native emitter.

use std::collections::HashSet;

const MESSAGES: u8 = 4;

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
enum Producer {
    Idle,
    Admitted { value: u8, before_request: bool },
    Written { value: u8, before_request: bool },
}

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
enum Consumer {
    Idle,
    Testing { observed_close: bool },
    Copied(u8),
}

#[derive(Clone, Debug, Eq, Hash, PartialEq)]
struct Queue {
    slots: Vec<Option<u8>>,
    producer: Producer,
    consumer: Consumer,
    next_value: u8,
    head: u8,
    tail: u8,
    observed_head: u8,
    observed_tail: u8,
    sender_closed: bool,
    receiver_closing: bool,
    producer_saw_close: bool,
    consumer_saw_close: bool,
    reclaimed: bool,
    published: Vec<u8>,
    received: Vec<u8>,
    rejected: Vec<u8>,
}

#[derive(Default)]
struct Coverage {
    stale_full: bool,
    stale_empty: bool,
    publish_after_request: bool,
    request_with_unpublished_payload: bool,
    drained_after_close: bool,
    wrapped: bool,
}

impl Queue {
    fn new(capacity: usize) -> Self {
        Self {
            slots: vec![None; capacity + 1],
            producer: Producer::Idle,
            consumer: Consumer::Idle,
            next_value: 0,
            head: 0,
            tail: 0,
            observed_head: 0,
            observed_tail: 0,
            sender_closed: false,
            receiver_closing: false,
            producer_saw_close: false,
            consumer_saw_close: false,
            reclaimed: false,
            published: Vec::new(),
            received: Vec::new(),
            rejected: Vec::new(),
        }
    }

    fn slot(&self, index: u8) -> usize {
        usize::from(index) % self.slots.len()
    }

    fn check(&self) {
        assert!(self.observed_head <= self.head);
        assert!(self.head <= self.observed_tail && self.observed_tail <= self.tail);
        assert!(usize::from(self.tail - self.head) < self.slots.len());
        assert_eq!(self.tail as usize, self.published.len());
        assert_eq!(self.head as usize, self.received.len());
        assert_eq!(self.received, self.published[..usize::from(self.head)]);

        let mut expected_slots = vec![None; self.slots.len()];
        for at in self.head..self.tail {
            expected_slots[self.slot(at)] = Some(self.published[usize::from(at)]);
        }
        if let Producer::Written { value, .. } = self.producer {
            assert_eq!(expected_slots[self.slot(self.tail)], None);
            expected_slots[self.slot(self.tail)] = Some(value);
        }
        assert_eq!(self.slots, expected_slots);
        if let Consumer::Copied(value) = self.consumer {
            assert_eq!(self.slots[self.slot(self.head)], Some(value));
        }
        if self.reclaimed {
            assert!(self.sender_closed);
            assert_eq!(self.head, self.tail);
            assert_eq!(self.producer, Producer::Idle);
            assert_eq!(self.consumer, Consumer::Idle);
        }

        // The consumer's copied bytes acquire ownership at head publication.
        let mut owners: Vec<_> = self.slots.iter().flatten().copied().collect();
        owners.extend(&self.received);
        owners.extend(&self.rejected);
        if let Producer::Admitted { value, .. } = self.producer {
            owners.push(value);
        }
        owners.sort_unstable();
        assert!(owners.into_iter().eq(0..self.next_value));
    }

    fn produce(&self, next: &mut Vec<Self>, coverage: &mut Coverage) {
        match self.producer {
            Producer::Idle if !self.sender_closed => {
                next.push(Self {
                    sender_closed: true,
                    ..self.clone()
                });
                if self.next_value == MESSAGES {
                    return;
                }
                let value = self.next_value;
                if !self.producer_saw_close {
                    next.push(Self {
                        producer: Producer::Admitted {
                            value,
                            before_request: !self.receiver_closing,
                        },
                        next_value: value + 1,
                        ..self.clone()
                    });
                }
                if self.receiver_closing {
                    let mut closed = Self {
                        producer_saw_close: true,
                        next_value: value + 1,
                        ..self.clone()
                    };
                    closed.rejected.push(value);
                    next.push(closed);
                }
            }
            Producer::Admitted {
                value,
                before_request,
            } => {
                for observed_head in self.observed_head..=self.head {
                    let mut send = Self {
                        observed_head,
                        ..self.clone()
                    };
                    if send.slot(send.tail + 1) == send.slot(observed_head) {
                        coverage.stale_full |= self.head != observed_head
                            && usize::from(self.tail - self.head) + 1 < self.slots.len();
                        send.producer = Producer::Idle;
                        send.rejected.push(value);
                    } else {
                        let slot = send.slot(send.tail);
                        assert_eq!(send.slots[slot], None, "write to a live slot");
                        assert!(usize::from(send.tail - send.head) + 1 < send.slots.len());
                        send.slots[slot] = Some(value);
                        send.producer = Producer::Written {
                            value,
                            before_request,
                        };
                    }
                    next.push(send);
                }
            }
            Producer::Written {
                value,
                before_request,
            } => {
                let mut publish = Self {
                    tail: self.tail + 1,
                    producer: Producer::Idle,
                    ..self.clone()
                };
                publish.published.push(value);
                coverage.wrapped |= publish.slot(publish.tail) == 0;
                coverage.publish_after_request |= before_request && self.receiver_closing;
                next.push(publish);
            }
            Producer::Idle => {}
        }
    }

    fn consume(&self, next: &mut Vec<Self>, coverage: &mut Coverage) {
        match self.consumer {
            Consumer::Idle => {
                if !self.receiver_closing {
                    coverage.request_with_unpublished_payload |=
                        matches!(self.producer, Producer::Written { .. });
                    next.push(Self {
                        receiver_closing: true,
                        ..self.clone()
                    });
                }
                if !self.consumer_saw_close {
                    next.push(Self {
                        consumer: Consumer::Testing {
                            observed_close: false,
                        },
                        ..self.clone()
                    });
                }
                if self.sender_closed {
                    next.push(Self {
                        consumer: Consumer::Testing {
                            observed_close: true,
                        },
                        consumer_saw_close: true,
                        ..self.clone()
                    });
                    if self.head == self.tail {
                        next.push(Self {
                            reclaimed: true,
                            ..self.clone()
                        });
                    }
                }
            }
            Consumer::Testing { observed_close } => {
                // Acquiring sender close also observes its preceding tail releases.
                let earliest = if observed_close {
                    self.tail
                } else {
                    self.observed_tail
                };
                for observed_tail in earliest..=self.tail {
                    let mut receive = Self {
                        consumer: Consumer::Idle,
                        observed_tail,
                        ..self.clone()
                    };
                    if receive.slot(receive.head) == receive.slot(observed_tail) {
                        if observed_close {
                            assert_eq!(self.head, self.tail, "closed receive hid a publication");
                        } else {
                            coverage.stale_empty |= observed_tail != self.tail;
                        }
                    } else {
                        assert!(observed_tail > self.head, "read from an unpublished slot");
                        let value =
                            self.slots[self.slot(self.head)].expect("acquired payload was written");
                        assert_eq!(value, self.published[usize::from(self.head)]);
                        receive.consumer = Consumer::Copied(value);
                        coverage.drained_after_close |= observed_close;
                    }
                    next.push(receive);
                }
            }
            Consumer::Copied(value) => {
                let mut take = Self {
                    head: self.head + 1,
                    consumer: Consumer::Idle,
                    ..self.clone()
                };
                assert_eq!(take.slots[self.slot(self.head)].take(), Some(value));
                take.received.push(value);
                next.push(take);
            }
        }
    }
}

#[test]
fn bounded_spsc_transitions_preserve_fifo_owners_and_reclamation() {
    let mut coverage = Coverage::default();
    for capacity in 0..=3 {
        let mut seen = HashSet::new();
        let mut waiting = vec![Queue::new(capacity)];
        while let Some(state) = waiting.pop() {
            if !seen.insert(state.clone()) {
                continue;
            }
            state.check();
            if !state.reclaimed {
                state.produce(&mut waiting, &mut coverage);
                state.consume(&mut waiting, &mut coverage);
            }
        }
        assert!(seen.iter().any(|state| state.reclaimed));
    }
    assert!(coverage.stale_full && coverage.stale_empty);
    assert!(coverage.request_with_unpublished_payload && coverage.publish_after_request);
    assert!(coverage.drained_after_close && coverage.wrapped);
}
