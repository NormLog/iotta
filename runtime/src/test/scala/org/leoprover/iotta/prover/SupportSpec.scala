package org.leoprover.iotta.prover

import org.leoprover.iotta.NormIndex
import org.scalatest.funsuite.AnyFunSuite
import scala.collection.mutable

/** Checks the minimal supports indexed for a single split clause and SoS mark. */
class SupportSpec extends AnyFunSuite {
  test("a smaller support removes all strict supersets and preserves incomparable supports") {
    val supports = mutable.ArrayBuffer(Set(1, 2), Set(2, 3), Set(1, 3, 4))
    assert(SplitSearch.addMinimalSupport(supports, Set(2)))
    assert(supports.toSet == Set(Set(2), Set(1, 3, 4)))
    assert(!SplitSearch.addMinimalSupport(supports, Set(2)))
    assert(!SplitSearch.addMinimalSupport(supports, Set(1, 2)))
    assert(supports.size == 2)
  }

  test("the empty support subsumes every other support") {
    val supports = mutable.ArrayBuffer.empty[Set[NormIndex]]
    assert(SplitSearch.addMinimalSupport(supports, Set(1)))
    assert(SplitSearch.addMinimalSupport(supports, Set(2)))
    assert(SplitSearch.addMinimalSupport(supports, Set.empty))
    assert(supports.toList == List(Set.empty[NormIndex]))
    assert(!SplitSearch.addMinimalSupport(supports, Set(3)))
  }
}
