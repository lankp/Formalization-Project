/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedQCoh/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; names,
docstrings.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Preliminaries.DerivedCategories.DerivedQCoh.DerivedEquivalence
public import SchemeTheory.Schemes.DerivedQCoh.QuasiCoherentAbelian

/-!
# Objects of the derived category with quasi-coherent cohomology, on an affine scheme

An object of `D(𝒪_X)` lies in `D_QCoh(𝒪_X)` if its cohomology sheaves are quasi-coherent.  For
`X = Spec A`, [Stacks, Tag 06Z0] states that the functors of the triangle
`D(QCoh(𝒪_X)) → D_QCoh(𝒪_X) → D(A) → D(QCoh(𝒪_X))` are equivalences of triangulated
categories.  This file has the third one, `M ↦ M^~`, and the first one as a functor to `D(𝒪_X)`.

## Main definitions

* `DCAG.DerivedQCoh.IsDQCoh`: membership in `D_QCoh(𝒪_X)`, for a sheaf of rings on a site.
* `DCAG.DerivedQCoh.derivedTildeEquiv`: the equivalence `D(A) ≌ D(QCoh(𝒪_{Spec A}))`.
* `DCAG.DerivedQCoh.derivedQCohι`: the functor `D(QCoh(𝒪_{Spec A})) ⥤ D(𝒪_{Spec A})`.

## Main results

* `CategoryTheory.ObjectProperty.preservesFiniteLimits_ι` and
  `CategoryTheory.ObjectProperty.preservesFiniteColimits_ι`: the inclusion of a full subcategory
  closed under kernels, cokernels and finite products is exact.
* `DCAG.DerivedQCoh.isDQCoh_Q_obj`: a complex of quasi-coherent modules lies in `D_QCoh(𝒪_X)`.

## References

* [Stacks Project, Tag 06Z0](https://stacks.math.columbia.edu/tag/06Z0)
* [Stacks Project, Tag 06VT](https://stacks.math.columbia.edu/tag/06VT)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty AlgebraicGeometry

universe w w' u u₁ v₁ u₂ v₂ u₃

namespace CategoryTheory.ObjectProperty

variable {A : Type u₂} [Category.{v₂} A] [Abelian A] (P : ObjectProperty A) [P.ContainsZero]
  [P.IsClosedUnderKernels] [P.IsClosedUnderCokernels] [P.IsClosedUnderFiniteProducts]

/-- The inclusion of a full subcategory closed under kernels, cokernels and finite products
preserves finite limits. -/
theorem preservesFiniteLimits_ι : PreservesFiniteLimits P.ι := by
  have : ∀ {X Y : P.FullSubcategory} (f : X ⟶ Y), PreservesLimit (parallelPair f 0) P.ι :=
    fun f ↦ P.preservesKernels_ι f
  exact Functor.preservesFiniteLimits_of_preservesKernels P.ι

/-- The inclusion of a full subcategory closed under kernels, cokernels and finite products
preserves finite colimits. -/
theorem preservesFiniteColimits_ι : PreservesFiniteColimits P.ι := by
  have : ∀ {X Y : P.FullSubcategory} (f : X ⟶ Y), PreservesColimit (parallelPair f 0) P.ι :=
    fun f ↦ P.preservesCokernels_ι f
  exact Functor.preservesFiniteColimits_of_preservesCokernels P.ι

omit [P.ContainsZero] [P.IsClosedUnderFiniteProducts] in
/-- If the terms of a complex lie in a full subcategory closed under kernels, cokernels and
isomorphisms, then so do its cohomology objects. -/
theorem prop_homology_of_prop_X [P.IsClosedUnderIsomorphisms] {ι : Type u₃} {c : ComplexShape ι}
    (K : HomologicalComplex A c) (hK : ∀ j, P (K.X j)) (i : ι) : P (K.homology i) := by
  have hker : P (kernel (K.sc i).g) := P.prop_kernel _ (hK _) (hK _)
  exact P.prop_of_iso (ShortComplex.homologyIsoCokernelLift (K.sc i)).symm
    (P.prop_cokernel _ (hK _) hker)

end CategoryTheory.ObjectProperty

namespace DCAG.DerivedQCoh

section IsDQCoh

variable {C : Type u₁} [Category.{v₁} C] [HasBinaryProducts C] {J : GrothendieckTopology C}
  {R : Sheaf J RingCat.{u}} [∀ X : C, HasSheafify (J.over X) AddCommGrpCat.{u}]
  [∀ X : C, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasDerivedCategory.{w} (SheafOfModules.{u} R)]

/-- An object of `D(𝒪_X)` lies in `D_QCoh(𝒪_X)` if its cohomology sheaves are quasi-coherent. -/
def IsDQCoh (E : DerivedCategory (SheafOfModules.{u} R)) : Prop :=
  ∀ i : ℤ, ((DerivedCategory.homologyFunctor (SheafOfModules.{u} R) i).obj E).IsQuasicoherent

omit [HasBinaryProducts C] in
/-- An object isomorphic to an object of `D_QCoh(𝒪_X)` lies in `D_QCoh(𝒪_X)`. -/
theorem isDQCoh_of_iso {E E' : DerivedCategory (SheafOfModules.{u} R)} (e : E ≅ E')
    (h : IsDQCoh E) : IsDQCoh E' := fun i ↦
  (SheafOfModules.isQuasicoherent R).prop_of_iso
    ((DerivedCategory.homologyFunctor (SheafOfModules.{u} R) i).mapIso e) (h i)

omit [HasBinaryProducts C] in
/-- A complex of quasi-coherent modules defines an object of `D_QCoh(𝒪_X)`. -/
theorem isDQCoh_Q_obj [(SheafOfModules.isQuasicoherent R).IsClosedUnderKernels]
    [(SheafOfModules.isQuasicoherent R).IsClosedUnderCokernels]
    (K : CochainComplex (SheafOfModules.{u} R) ℤ) (hK : ∀ j, (K.X j).IsQuasicoherent) :
    IsDQCoh (DerivedCategory.Q.obj K) := fun i ↦
  (SheafOfModules.isQuasicoherent R).prop_of_iso
    (((DerivedCategory.homologyFunctorFactors (SheafOfModules.{u} R) i).app K).symm)
    ((SheafOfModules.isQuasicoherent R).prop_homology_of_prop_X K hK i)

end IsDQCoh

section Affine

variable (R : CommRingCat.{u})

/-- The equivalence `M ↦ M^~` from `R`-modules to quasi-coherent `𝒪_{Spec R}`-modules is
additive. -/
instance tildeEquiv_functor_additive : (tildeEquiv (R := R)).functor.Additive := by
  have h : ((tildeEquiv (R := R)).functor ⋙
      ObjectProperty.ι (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf)).Additive :=
    Functor.additive_of_iso (F := tilde.functor R) (Iso.refl _)
  exact Functor.additive_of_comp_faithful _
    (ObjectProperty.ι (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf))

variable [HasDerivedCategory.{w} (ModuleCat.{u} R)]
  [HasDerivedCategory.{w'}
    (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf).FullSubcategory]

/-- **The equivalence `D(A) ≌ D(QCoh(𝒪_{Spec A}))`** induced by `M ↦ M^~`, the third functor of
[Stacks, Tag 06Z0]. -/
@[stacks 06Z0 "the third functor"]
def derivedTildeEquiv : DerivedCategory (ModuleCat.{u} R) ≌
    DerivedCategory (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf).FullSubcategory :=
  Equivalence.mapDerivedCategory (tildeEquiv (R := R))

/-- The functor of `derivedTildeEquiv` is induced by the exact functor `M ↦ M^~`. -/
@[simp]
lemma derivedTildeEquiv_functor :
    (derivedTildeEquiv R).functor = (tildeEquiv (R := R)).functor.mapDerivedCategory :=
  rfl

/-- The inverse of `derivedTildeEquiv` is induced by the exact functor `M ↦ Γ(Spec A, M)`. -/
@[simp]
lemma derivedTildeEquiv_inverse :
    (derivedTildeEquiv R).inverse = (tildeEquiv (R := R)).inverse.mapDerivedCategory :=
  rfl

/-- The functor of `derivedTildeEquiv` commutes with the shift. -/
instance : (derivedTildeEquiv R).functor.CommShift ℤ :=
  inferInstanceAs ((tildeEquiv (R := R)).functor.mapDerivedCategory.CommShift ℤ)

/-- The functor of `derivedTildeEquiv` is triangulated. -/
instance : (derivedTildeEquiv R).functor.IsTriangulated :=
  inferInstanceAs ((tildeEquiv (R := R)).functor.mapDerivedCategory.IsTriangulated)

/-- The inclusion of the quasi-coherent `𝒪_{Spec R}`-modules into all modules is left exact. -/
instance preservesFiniteLimits_ι_isQuasicoherent : PreservesFiniteLimits
    (ObjectProperty.ι (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf)) :=
  preservesFiniteLimits_ι _

/-- The inclusion of the quasi-coherent `𝒪_{Spec R}`-modules into all modules is right exact. -/
instance preservesFiniteColimits_ι_isQuasicoherent : PreservesFiniteColimits
    (ObjectProperty.ι (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf)) :=
  preservesFiniteColimits_ι _

variable [HasDerivedCategory.{w} (SheafOfModules.{u} (Spec R).ringCatSheaf)]

/-- The functor `D(QCoh(𝒪_{Spec R})) ⥤ D(𝒪_{Spec R})` induced by the inclusion, of [Stacks, Tag
06VT]. -/
def derivedQCohι :
    DerivedCategory (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf).FullSubcategory ⥤
      DerivedCategory (SheafOfModules.{u} (Spec R).ringCatSheaf) :=
  (ObjectProperty.ι (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf)).mapDerivedCategory

/-- The functor `derivedQCohι` commutes with the shift. -/
instance : (derivedQCohι R).CommShift ℤ :=
  inferInstanceAs
    ((ObjectProperty.ι (SheafOfModules.isQuasicoherent
      (Spec R).ringCatSheaf)).mapDerivedCategory.CommShift ℤ)

/-- The functor `derivedQCohι` is triangulated. -/
instance : (derivedQCohι R).IsTriangulated :=
  inferInstanceAs
    ((ObjectProperty.ι (SheafOfModules.isQuasicoherent
      (Spec R).ringCatSheaf)).mapDerivedCategory.IsTriangulated)

end Affine

end DCAG.DerivedQCoh

end
