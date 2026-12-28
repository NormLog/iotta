package org.leoprover.iotta.prover

import org.leoprover.iotta.*
import org.scalatest.funsuite.AnyFunSuite

/** Checks given-clause selection and its use in Boolean resolution. */
class SizeAgeQueueSpec extends AnyFunSuite {
  test("every fifth selection takes the oldest clause and weight ties favour earlier steps") {
    val pending = SizeAgeQueue[StepIndex]()
    val weights = Vector(9, 8, 2, 1, 1, 2, 2, 2, 2, 2, 2, 2)
    for (i <- weights.indices) pending.enqueue(i, weights(i))
    val order = Vector.fill(weights.size)(pending.dequeue())
    assert(order == Vector(3, 4, 2, 5, 0, 6, 7, 8, 9, 1, 10, 11))
    assert(!pending.nonEmpty)
  }

  test("each search keeps its own cycle across new arrivals and an empty queue") {
    val split = SizeAgeQueue[StepIndex]()
    val bool = SizeAgeQueue[BooleanStepIndex]()
    for (i <- 0 until 4) {
      split.enqueue(i, 1)
      assert(split.dequeue() == i)
    }
    for (pending <- Seq(split, bool)) {
      pending.enqueue(4, 3)
      pending.enqueue(5, 1)
    }
    assert(split.dequeue() == 4)
    assert(bool.dequeue() == 5)
    assert(split.dequeue() == 5)
    assert(bool.dequeue() == 4)
  }

  test("Boolean search selects complementary units before an older binary clause with either SoS setting") {
    val logic = Logic(OutOperator.Out1, throughput = false, OutputMode.Credulous(Vector.empty))
    val norms = Vector("p", "q").map(name => Annotated(name, Norm(Formula.Const(true), Formula.Atom(name))))
    val theory = Theory(Annotated("logic", logic), norms, Vector.empty)
    val goal = Annotated("goal", Formula.Atom("p"))
    val proof = Prover.prove(theory, goal).get.asInstanceOf[CredulousProof]
    val all = Set(1, 2)
    val both = FeasibilityCertificate.find(theory, all).get
    for (sos <- Seq(true, false)) {
      val search = BooleanSearch(sos)
      search.offer(Extend(proof.certificate, 1, all))
      search.offer(Extend(both, 1, all))
      search.offer(Deny(proof.derivation))
      search.advance()
      search.advance()
      val (steps, root) = search.refutation.get
      assert(steps(root).clause.isEmpty)
      assert(steps(root).rule == BooleanResolution)
      assert(steps(root).sosMarked == sos)
      assert(BooleanResolution((2, steps(2)), (1, steps(1)), -1).contains(steps(root).inference))
    }
  }
}
