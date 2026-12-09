import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.GroupTheory.Congruence.Defs
import Mathlib.Data.ENat.Lattice
import Mathlib.Algebra.Group.Subsemigroup.Basic

-- SPDX-License-Identifier: Apache-2.0
-- Definitions adapted from TrureTuring at 837f9c718ae0607cf45876459311ba4677717d22.
-- https://github.com/the-omega-institute/trureturing/blob/837f9c718ae0607cf45876459311ba4677717d22/D5/S0/Certificates/Algebra/WangConjecture326Refutation.lean
-- https://github.com/the-omega-institute/trureturing/blob/837f9c718ae0607cf45876459311ba4677717d22/LICENSE

/-- Positive cyclic generation does not adjoin a zeroth multiple. -/
def WangConjecture326.cyclic {S : Type*} [AddSemigroup S] (a : S) : AddSubsemigroup S :=
  AddSubsemigroup.closure {a}

/-- Every individual positive cyclic subsemigroup is finite. -/
def WangConjecture326.Periodic (S : Type*) [AddSemigroup S] : Prop :=
  ∀ a : S, (WangConjecture326.cyclic a : Set S).Finite

/-- Idempotency in the actual positive cyclic subsemigroup. -/
def WangConjecture326.IsCyclicIdempotent {S : Type*} [AddSemigroup S] (a e : S) : Prop :=
  e ∈ WangConjecture326.cyclic a ∧ e + e = e

/-- Choice of the cyclic idempotent; the fallback is unused for periodic S. -/
noncomputable def WangConjecture326.cyclicIdempotent {S : Type*} [AddSemigroup S] (a : S) : S := by
  classical
  exact if h : ∃ e, WangConjecture326.IsCyclicIdempotent a e then h.choose else a

/-- A group identity may be any element of the positive cyclic subsemigroup. -/
def WangConjecture326.CyclicIsGroup {S : Type*} [AddSemigroup S] (a : S) : Prop :=
  ∃ e ∈ WangConjecture326.cyclic a, (∀ x ∈ WangConjecture326.cyclic a, e + x = x) ∧
    ∀ x ∈ WangConjecture326.cyclic a, ∃ y ∈ WangConjecture326.cyclic a, x + y = e

/-- A factor in the ordinary semigroup algebra over a commutative unitary ring. -/
noncomputable def WangConjecture326.factor {S R : Type*} [AddCommSemigroup S] [CommRing R] (a : S) (c : R) :
    AddMonoidAlgebra R S :=
  AddMonoidAlgebra.single a 1 - AddMonoidAlgebra.single (WangConjecture326.cyclicIdempotent a) c

/-- Nonempty products require no unit in the semigroup algebra.
Length zero contributes only zero to the length supremum. -/
noncomputable def WangConjecture326.factorProduct {S R : Type*} [AddCommSemigroup S] [CommRing R] :
    List S → (ℕ → R) → AddMonoidAlgebra R S
  | [], _ => 0
  | a :: l, c => (l.zipIdx).foldl
      (fun p xi => p * WangConjecture326.factor xi.1 (c (xi.2 + 1))) (WangConjecture326.factor a (c 0))

/-- Each occupied position has its own independently quantified nonzero coefficient. -/
def WangConjecture326.GoodSequence {S R : Type*} [AddCommSemigroup S] [CommRing R] (l : List S) : Prop :=
  ∀ c : ℕ → R, (∀ i, i < l.length → c i ≠ 0) → WangConjecture326.factorProduct l c ≠ 0

/-- Supremum of all finite admissible lengths; top means unbounded finite lengths. -/
noncomputable def WangConjecture326.algebraicD (S R : Type*) [AddCommSemigroup S] [CommRing R] : ℕ∞ :=
  ⨆ (l : List S) (_ : WangConjecture326.GoodSequence (R := R) l),
    (l.length : ℕ∞)

/-- Principal ideals include their generator even when S has no identity. -/
def WangConjecture326.principalIdeal {S : Type*} [AddSemigroup S] (a : S) : Set S :=
  {x | x = a ∨ ∃ c, x = a + c}

/-- The actual Green relation in a commutative semigroup. -/
def WangConjecture326.greenCon (S : Type*) [AddCommSemigroup S] : AddCon S where
  r a b := WangConjecture326.principalIdeal a = WangConjecture326.principalIdeal b
  iseqv := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩
  add' := by
    intro a b c d hab hcd
    have move {a b c : S} (h : WangConjecture326.principalIdeal a = WangConjecture326.principalIdeal b) :
        WangConjecture326.principalIdeal (a+c) = WangConjecture326.principalIdeal (b+c) := by
      have step {a b : S} (h : a ∈ WangConjecture326.principalIdeal b) :
          WangConjecture326.principalIdeal (a+c) ⊆ WangConjecture326.principalIdeal (b+c) := by
        rcases h with rfl | ⟨z, rfl⟩
        · exact Set.Subset.rfl
        · rintro x (rfl | ⟨w, rfl⟩)
          · exact Or.inr ⟨z, by ac_rfl⟩
          · exact Or.inr ⟨z+w, by ac_rfl⟩
      apply Set.Subset.antisymm
      · apply step
        rw [← h]
        exact Or.inl rfl
      · apply step
        rw [h]
        exact Or.inl rfl
    exact (move hab).trans (by simpa [add_comm] using move (c := b) hcd)

/-- The empty sequence sums only to an identity already present in S. -/
def WangConjecture326.SequenceSum {S : Type*} [AddSemigroup S] : List S → S → Prop
  | [], a => ∀ x : S, a + x = x ∧ x + a = x
  | x :: l, a => l.foldl (· + ·) x = a

/-- No proper subsequence, including the empty one, has the same sum. -/
def WangConjecture326.IrreducibleAt {S : Type*} [AddSemigroup S] (l : List S) (a : S) : Prop :=
  WangConjecture326.SequenceSum l a ∧ ∀ u, u.Sublist l → u.length < l.length → ¬ WangConjecture326.SequenceSum u a

/-- Relative Davenport length for sequences with a prescribed sum. -/
noncomputable def WangConjecture326.relativeD {S : Type*} [AddSemigroup S] (a : S) : ℕ∞ :=
  ⨆ (l : List S) (_ : WangConjecture326.IrreducibleAt l a), (l.length : ℕ∞)

/-- Exactly the source's supremum over nongroup positive cyclic elements. -/
noncomputable def WangConjecture326.nongroupSup (S : Type*) [AddCommSemigroup S] : ℕ∞ :=
  ⨆ (a : S) (_ : ¬ WangConjecture326.CyclicIsGroup a),
    WangConjecture326.relativeD ((WangConjecture326.greenCon S).toQuotient a)

/-- The complete universal implication of arXiv:2509.18724v1 Conjecture 3.26. -/
def wishpool_target_prop : Prop :=
  ∀ (S : Type) [AddCommSemigroup S], WangConjecture326.Periodic S →
    ∀ (R : Type) [CommRing R],
      WangConjecture326.algebraicD S R < ⊤ → WangConjecture326.nongroupSup S < ⊤
