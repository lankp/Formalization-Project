/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PseudoCoherent/TriangleLemmas.lean and
StacksFrontier/AlgebraicGeometry/PseudoCoherent/Restriction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Defs
import Preliminaries.CohomologyOfSheaves.StrictlyPerfectRestriction.RestrictModules

/-!
# First properties of pseudo-coherence

On a ringed space, strictly perfect complexes are pseudo-coherent, and `m`-pseudo-coherence implies
`m'`-pseudo-coherence for `m ≤ m'`.

## Main results

* `AlgebraicGeometry.RingedSpace.isPseudoCoherentComplex_of_isStrictlyPerfect` and
  `AlgebraicGeometry.RingedSpace.isPseudoCoherent_Q_obj_of_isStrictlyPerfect`: strictly perfect
  complexes are pseudo-coherent.
* `AlgebraicGeometry.RingedSpace.IsPseudoCoherentComplexFrom.mono` and
  `AlgebraicGeometry.RingedSpace.IsPseudoCoherentFrom.mono`: monotonicity in `m`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace StrictlyPerfect

universe u d

namespace StrictlyPerfect

/-- A complex whose terms are zero is strictly perfect. -/
theorem isStrictlyPerfect_of_forall_isZero {X : AlgebraicGeometry.RingedSpace.{u, u}}
    {E : CochainComplex (OXMod.{u, u} X) ℤ} (h : ∀ i, IsZero (E.X i)) : IsStrictlyPerfect E where
  bounded := by simp [h]
  directSummand i := isDirectSummandOfFiniteFree_of_isZero (h i)

end StrictlyPerfect

namespace AlgebraicGeometry.RingedSpace

variable {X : RingedSpace.{u, u}}

/-- A strictly perfect complex is `m`-pseudo-coherent for every `m`. -/
theorem isPseudoCoherentComplexFrom_of_isStrictlyPerfect
    {E : CochainComplex (OXMod.{u, u} X) ℤ} (h : IsStrictlyPerfect E) (m : ℤ) :
    IsPseudoCoherentComplexFrom E m :=
  fun _ ↦ ⟨⊤, trivial, restrictComplex E ⊤, isStrictlyPerfect_restrictComplex h ⊤, 𝟙 _,
    fun _ _ ↦ by rw [HomologicalComplex.homologyMap_id]; infer_instance,
    by rw [HomologicalComplex.homologyMap_id]; infer_instance⟩

/-- A strictly perfect complex is pseudo-coherent. -/
theorem isPseudoCoherentComplex_of_isStrictlyPerfect
    {E : CochainComplex (OXMod.{u, u} X) ℤ} (h : IsStrictlyPerfect E) : IsPseudoCoherentComplex E :=
  fun m ↦ isPseudoCoherentComplexFrom_of_isStrictlyPerfect h m

/-- An `m`-pseudo-coherent complex is `m'`-pseudo-coherent for `m ≤ m'`. -/
theorem IsPseudoCoherentComplexFrom.mono {E : CochainComplex (OXMod.{u, u} X) ℤ} {m m' : ℤ}
    (h : IsPseudoCoherentComplexFrom E m) (hm : m ≤ m') : IsPseudoCoherentComplexFrom E m' := by
  intro x
  obtain ⟨U, hxU, P, hP, α, hiso, hepi⟩ := h x
  refine ⟨U, hxU, P, hP, α, fun j hj ↦ hiso j (hm.trans_lt hj), ?_⟩
  rcases hm.eq_or_lt with rfl | hlt
  · exact hepi
  · have := hiso m' hlt
    infer_instance

variable [HasDerivedCategory.{d} (OXMod.{u, u} X)]

/-- The object of the derived category given by an `m`-pseudo-coherent complex is
`m`-pseudo-coherent. -/
theorem IsPseudoCoherentComplexFrom.isPseudoCoherentFrom_Q
    {K : CochainComplex (OXMod.{u, u} X) ℤ} {m : ℤ} (hK : IsPseudoCoherentComplexFrom K m) :
    IsPseudoCoherentFrom (DerivedCategory.Q.obj K) m :=
  ⟨K, hK, ⟨Iso.refl _⟩⟩

/-- The object of the derived category given by a strictly perfect complex is pseudo-coherent. -/
theorem isPseudoCoherent_Q_obj_of_isStrictlyPerfect {P : CochainComplex (OXMod.{u, u} X) ℤ}
    (h : IsStrictlyPerfect P) : IsPseudoCoherent (DerivedCategory.Q.obj P) :=
  ⟨P, isPseudoCoherentComplex_of_isStrictlyPerfect h, ⟨Iso.refl _⟩⟩

variable {E : DerivedCategory (OXMod.{u, u} X)}

open scoped ZeroObject in
/-- A zero object of the derived category is pseudo-coherent. -/
theorem isPseudoCoherent_of_isZero (h : IsZero E) : IsPseudoCoherent E :=
  ⟨0, isPseudoCoherentComplex_of_isStrictlyPerfect
      (isStrictlyPerfect_of_forall_isZero fun i ↦
        (HomologicalComplex.eval _ _ i).map_isZero (isZero_zero _)),
    ⟨(DerivedCategory.Q.map_isZero (isZero_zero _)).iso h⟩⟩

variable {E' : DerivedCategory (OXMod.{u, u} X)}

/-- An object isomorphic to an `m`-pseudo-coherent object is `m`-pseudo-coherent. -/
theorem IsPseudoCoherentFrom.of_iso {m : ℤ} (h : IsPseudoCoherentFrom E m) (e : E ≅ E') :
    IsPseudoCoherentFrom E' m := by
  obtain ⟨K, hK, ⟨g⟩⟩ := h
  exact ⟨K, hK, ⟨g ≪≫ e⟩⟩

/-- An object isomorphic to a pseudo-coherent object is pseudo-coherent. -/
theorem IsPseudoCoherent.of_iso (h : IsPseudoCoherent E) (e : E ≅ E') : IsPseudoCoherent E' := by
  obtain ⟨K, hK, ⟨g⟩⟩ := h
  exact ⟨K, hK, ⟨g ≪≫ e⟩⟩

/-- An `m`-pseudo-coherent object of the derived category is `m'`-pseudo-coherent for `m ≤ m'`. -/
theorem IsPseudoCoherentFrom.mono {m m' : ℤ} (h : IsPseudoCoherentFrom E m) (hm : m ≤ m') :
    IsPseudoCoherentFrom E m' := by
  obtain ⟨K, hK, e⟩ := h
  exact ⟨K, hK.mono hm, e⟩

/-- A pseudo-coherent object of the derived category is `m`-pseudo-coherent for every `m`. -/
theorem IsPseudoCoherent.isPseudoCoherentFrom (h : IsPseudoCoherent E) (m : ℤ) :
    IsPseudoCoherentFrom E m := by
  obtain ⟨K, hK, e⟩ := h
  exact ⟨K, hK m, e⟩

end AlgebraicGeometry.RingedSpace

end
