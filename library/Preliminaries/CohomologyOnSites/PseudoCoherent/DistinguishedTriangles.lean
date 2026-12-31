/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/PseudoCoherent/DistinguishedTriangles.lean,
StacksFrontier/CategoryTheory/Sites/Cohomology/PseudoCoherent/ShiftAndVanishing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; a proof through approximations; the
lemmas on complexes went to other files; the shift from both files; docstrings.
-/
module

public import Mathlib.Algebra.Homology.HomotopyCategory.ShortExact
public import Preliminaries.CohomologyOnSites.PseudoCoherent.Representatives
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Pseudo-coherence in distinguished triangles

Let `(C, O)` be a ringed site and `K ⟶ L ⟶ M ⟶ K[1]` a distinguished triangle of `D(O)`. This file
proves the statements of Tag 08FV on the pseudo-coherence of one of the three objects, given that of
the others.

## Main results

* `AlgebraicGeometry.RingedSite.approximationSieve_mappingCone_mem`: the mapping cone, over one
  object.
* `AlgebraicGeometry.RingedSite.isPseudoCoherentFrom_shift_iff`: the shift.
* `AlgebraicGeometry.RingedSite.isPseudoCoherentFrom_of_distinguished_one`,
  `AlgebraicGeometry.RingedSite.isPseudoCoherentFrom_of_distinguished_two`,
  `AlgebraicGeometry.RingedSite.isPseudoCoherentFrom_of_distinguished_three`: the three parts of Tag
  08FV.

## References

* [Stacks Project, Tag 08FV](https://stacks.math.columbia.edu/tag/08FV)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated CochainComplex
open DCAG.SheafOfModules.LocalCokernel
open DCAG.SheafOfModules.Tensor (ringSheaf)

universe u v w d

namespace AlgebraicGeometry.RingedSite

variable (X : RingedSite.{u, v, w})
  [∀ U : X.C, HasSheafify (X.J.over U) AddCommGrpCat.{w}]
  [∀ U : X.C, (X.J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasSheafify X.J AddCommGrpCat.{w}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]

attribute [local instance] ovFunctorLimits ovFunctorColimits overMapLimits overMapColimits
  iterHasSheafify iterWEq iterHasSheafifyAll iterWEqAll

/-! ### Complexes -/

section Complexes

variable {X} {K L : CochainComplex (SheafOfModules.{w} (ringSheaf X.O)) ℤ} (f : K ⟶ L) {m : ℤ}

/-- If `K|_U` has an approximation in the degrees `≥ m + 1` and `L|_U` one in the degrees `≥ m`,
then the objects over which the cone of `K ⟶ L` has an approximation in the degrees `≥ m` cover `U`.
-/
theorem HasStrictlyPerfectApproximation.approximationSieve_mappingCone_mem {U : X.C}
    (hK : X.HasStrictlyPerfectApproximation K (m + 1) U)
    (hL : X.HasStrictlyPerfectApproximation L m U) :
    X.approximationSieve (mappingCone f) m U ∈ X.J U := by
  obtain ⟨P, hP, α, hα⟩ := hK
  obtain ⟨Q, hQ, β, hβ⟩ := hL
  let F := SheafOfModules.overFunctor.{w} (ringSheaf X.O) U
  let Fc := F.mapHomologicalComplex (ComplexShape.up ℤ)
  let ι := P.ιStupidTrunc (ComplexShape.embeddingUpIntGE (m + 1))
  have hα := (isApproximation_ιStupidTrunc P (m + 1)).comp hα
  have hP := hP.stupidTrunc (m + 1)
  obtain ⟨S, hS, h⟩ := SheafOfModules.exists_coveringSieve_lift_homotopy hP m
    (fun j hj ↦ P.isZero_stupidTrunc_X _ j fun i ↦ by simp; lia) β hβ ((ι ≫ α) ≫ Fc.map f)
  refine X.J.superset_covering (fun V g hg ↦ ?_) hS
  obtain ⟨γ, ⟨H⟩⟩ := h g hg
  let G := SheafOfModules.overMap.{w} (ringSheaf X.O) g
  let Gc := G.mapHomologicalComplex (ComplexShape.up ℤ)
  obtain ⟨c, hc⟩ := IsApproximation.exists_mappingCone (f := Gc.map (Fc.map f))
      (α := Gc.map (ι ≫ α))
    (H.trans (.ofEq (Gc.map_comp _ _))) (hα.map G) (hβ.map G)
  exact X.hasStrictlyPerfectApproximation_of_overMap g
    (mappingCone_isStrictlyPerfect _ γ (SheafOfModules.isStrictlyPerfect_overMap _ g hP)
      (SheafOfModules.isStrictlyPerfect_overMap _ g hQ)) _ (hc.comp_quasiIso
        ((mappingCone.mapHomologicalComplexIso (Fc.map f) G).inv ≫
          Gc.map (mappingCone.mapHomologicalComplexIso f F).inv))

/-- The same if the objects with approximations of `K` and of `L` cover `U`. -/
theorem approximationSieve_mappingCone_mem {U : X.C}
    (hK : X.approximationSieve K (m + 1) U ∈ X.J U) (hL : X.approximationSieve L m U ∈ X.J U) :
    X.approximationSieve (mappingCone f) m U ∈ X.J U :=
  X.approximationSieve_mem_of_locally _ m _ (X.J.intersection_covering hK hL) fun _ _ hg ↦
    hg.1.approximationSieve_mappingCone_mem f hg.2

omit [HasSheafify X.J AddCommGrpCat.{w}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}] in
/-- The shift `K[n]` of an `m`-pseudo-coherent complex is `(m - n)`-pseudo-coherent. -/
@[sga "6 I 2.5" "a), bounded clause"]
theorem isPseudoCoherentComplexFrom_shift (hK : X.IsPseudoCoherentComplexFrom K m) (n : ℤ) :
    X.IsPseudoCoherentComplexFrom (K⟦n⟧) (m - n) := fun U ↦ by
  obtain ⟨S, hS, h⟩ := hK U
  refine ⟨S, hS, fun V g hg ↦ ?_⟩
  obtain ⟨P, hP, α, hα⟩ := h g hg
  exact ⟨_, SheafOfModules.isStrictlyPerfect_shift _ hP n, _,
      (IsApproximation.shift hα n).comp_quasiIso
    ((Functor.mapCochainComplexShiftIso (SheafOfModules.overFunctor.{w} (ringSheaf X.O) V)
      n).inv.app K)⟩

end Complexes

/-! ### Objects of the derived category -/

variable [HasDerivedCategory.{d} (SheafOfModules.{w} (ringSheaf X.O))]

/-- The shift `E[n]` is `(m - n)`-pseudo-coherent if and only if `E` is `m`-pseudo-coherent. -/
theorem isPseudoCoherentFrom_shift_iff (m n : ℤ)
    (E : DerivedCategory (SheafOfModules.{w} (ringSheaf X.O))) :
    X.IsPseudoCoherentFrom (E⟦n⟧) (m - n) ↔ X.IsPseudoCoherentFrom E m := by
  have h (m n : ℤ) (E : DerivedCategory (SheafOfModules.{w} (ringSheaf X.O)))
      (hE : X.IsPseudoCoherentFrom E m) : X.IsPseudoCoherentFrom (E⟦n⟧) (m - n) :=
    let ⟨K, hK, ⟨e⟩⟩ := hE
    ⟨K⟦n⟧, isPseudoCoherentComplexFrom_shift hK n,
      ⟨(DerivedCategory.Q.commShiftIso n).app K ≪≫ (CategoryTheory.shiftFunctor _ n).mapIso e⟩⟩
  refine ⟨fun hE ↦ ?_, h m n E⟩
  simpa using X.isPseudoCoherentFrom_of_iso _ (h _ (-n) _ hE) (shiftShiftNeg E n).symm

/-- **Tag 08FV, part (1).**  Let `K ⟶ L ⟶ M ⟶ K[1]` be a distinguished triangle.  If `K` is
`(m + 1)`-pseudo-coherent and `L` is `m`-pseudo-coherent, then `M` is `m`-pseudo-coherent. -/
@[stacks 08FV "part (1)"]
theorem isPseudoCoherentFrom_of_distinguished_one (m : ℤ)
    (T : Triangle (DerivedCategory (SheafOfModules.{w} (ringSheaf X.O))))
    (hT : T ∈ distinguishedTriangles) (hK : X.IsPseudoCoherentFrom T.obj₁ (m + 1))
    (hL : X.IsPseudoCoherentFrom T.obj₂ m) : X.IsPseudoCoherentFrom T.obj₃ m := by
  obtain ⟨K, L, f, ⟨e⟩⟩ := (DerivedCategory.mem_distTriang_iff T).1 hT
  refine ⟨mappingCone f, (X.isPseudoCoherentComplexFrom_iff_approximationSieve_mem _ m).2 fun U ↦
    approximationSieve_mappingCone_mem f
      ((X.isPseudoCoherentComplexFrom_iff_approximationSieve_mem K _).1 ?_ U)
      ((X.isPseudoCoherentComplexFrom_iff_approximationSieve_mem L m).1 ?_ U),
    ⟨(Triangle.π₃.mapIso e).symm⟩⟩
  · exact X.isPseudoCoherentComplexFrom_of_iso _ _ hK K (Triangle.π₁.mapIso e).symm
  · exact X.isPseudoCoherentComplexFrom_of_iso _ _ hL L (Triangle.π₂.mapIso e).symm

/-- **Tag 08FV, part (2).**  Let `K ⟶ L ⟶ M ⟶ K[1]` be a distinguished triangle.  If `K` and `M` are
`m`-pseudo-coherent, then so is `L`. -/
@[stacks 08FV "part (2)"]
theorem isPseudoCoherentFrom_of_distinguished_two (m : ℤ)
    (T : Triangle (DerivedCategory (SheafOfModules.{w} (ringSheaf X.O))))
    (hT : T ∈ distinguishedTriangles) (hK : X.IsPseudoCoherentFrom T.obj₁ m)
    (hM : X.IsPseudoCoherentFrom T.obj₃ m) : X.IsPseudoCoherentFrom T.obj₂ m :=
  X.isPseudoCoherentFrom_of_distinguished_one m T.invRotate (inv_rot_of_distTriang T hT)
    (by simpa using (X.isPseudoCoherentFrom_shift_iff m (-1) T.obj₃).2 hM) hK

/-- **Tag 08FV, part (3).**  Let `K ⟶ L ⟶ M ⟶ K[1]` be a distinguished triangle.  If `L` is
`(m + 1)`-pseudo-coherent and `M` is `m`-pseudo-coherent, then `K` is `(m + 1)`-pseudo-coherent. -/
@[stacks 08FV "part (3)"]
theorem isPseudoCoherentFrom_of_distinguished_three (m : ℤ)
    (T : Triangle (DerivedCategory (SheafOfModules.{w} (ringSheaf X.O))))
    (hT : T ∈ distinguishedTriangles) (hL : X.IsPseudoCoherentFrom T.obj₂ (m + 1))
    (hM : X.IsPseudoCoherentFrom T.obj₃ m) : X.IsPseudoCoherentFrom T.obj₁ (m + 1) := by
  refine (X.isPseudoCoherentFrom_shift_iff (m + 1) 1 T.obj₁).1 ?_
  simpa using X.isPseudoCoherentFrom_of_distinguished_one m T.rotate (rot_of_distTriang T hT) hL hM

end AlgebraicGeometry.RingedSite

end
