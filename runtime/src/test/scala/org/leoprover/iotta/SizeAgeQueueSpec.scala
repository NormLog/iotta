package org.leoprover.iotta

import org.scalatest.funsuite.AnyFunSuite

/** Checks selection by weight, index and insertion order. */
class SizeAgeQueueSpec extends AnyFunSuite {
  test("every fifth selection takes the oldest entry and weight ties favour smaller indices") {
    val pending = SizeAgeQueue[Int]()
    val weights = Vector(9, 8, 2, 1, 1, 2, 2, 2, 2, 2, 2, 2)
    for (i <- weights.indices) pending.enqueue(i, weights(i))
    val order = Vector.fill(weights.size)(pending.dequeue())
    assert(order == Vector(3, 4, 2, 5, 0, 6, 7, 8, 9, 1, 10, 11))
    assert(!pending.nonEmpty)
  }

  test("equal weights use index order while age uses insertion order") {
    val queue = SizeAgeQueue[String]()
    for (index <- Seq("z", "b", "c", "a", "e", "d")) queue.enqueue(index, 1)
    assert(Vector.fill(6)(queue.dequeue()) == Vector("a", "b", "c", "d", "z", "e"))
  }

  test("each queue keeps its own cycle across new arrivals and an empty queue") {
    val first = SizeAgeQueue[Int]()
    val second = SizeAgeQueue[Int]()
    for (i <- 0 until 4) {
      first.enqueue(i, 1)
      assert(first.dequeue() == i)
    }
    for (pending <- Seq(first, second)) {
      pending.enqueue(4, 3)
      pending.enqueue(5, 1)
    }
    assert(first.dequeue() == 4)
    assert(second.dequeue() == 5)
    assert(first.dequeue() == 5)
    assert(second.dequeue() == 4)
  }
}
