/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/CoherentSubmoduleColimit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentAbelian
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentSubquotientNoetherian
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.FiniteTypeQuasicoherentSubobjects
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.NoetherianSpaces
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentCokernelsUnconditional
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.Etale.Finite

/-!
# The coherent submodules of a quasi-coherent module

The coherent submodules of a quasi-coherent module `F` on a locally Noetherian algebraic space form
a filtered category.

## Main definitions

* `AlgebraicGeometry.Space.CoherentSubobject`: the category of coherent submodules of `F`.
* `AlgebraicGeometry.Space.coherentSubobjectCocone`: the cocone of their inclusions in `F`.

## Main results

* `AlgebraicGeometry.Space.isFiltered_coherentSubobject`: the category of coherent submodules is
  filtered.

## References

* [Stacks Project, Tag 07UV](https://stacks.math.columbia.edu/tag/07UV)
* [Stacks Project, Tag 07UC](https://stacks.math.columbia.edu/tag/07UC)
* [Stacks Project, Tag 07UD](https://stacks.math.columbia.edu/tag/07UD)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hX : IsAlgebraicSpace B S hS X)

/-- A subobject of `F` is coherent if its underlying module is. -/
def coherentSubobjectProperty (F : Modules.{u, u} B S hS X hX) :
    ObjectProperty (Subobject F) :=
  fun G ↦ IsCoherent B S hS X hX (G : Modules.{u, u} B S hS X hX)

/-- The category of coherent submodules of `F`, with the inclusions as morphisms. -/
abbrev CoherentSubobject (F : Modules.{u, u} B S hS X hX) :=
  (coherentSubobjectProperty B S hS X hX F).FullSubcategory

/-- The diagram of the coherent submodules of `F`. -/
noncomputable def coherentSubobjectFunctor (F : Modules.{u, u} B S hS X hX) :
    CoherentSubobject B S hS X hX F ⥤ Modules.{u, u} B S hS X hX :=
  (coherentSubobjectProperty B S hS X hX F).ι ⋙ Subobject.underlying

/-- The cocone of the inclusions of the coherent submodules in `F`. -/
noncomputable def coherentSubobjectCocone (F : Modules.{u, u} B S hS X hX) :
    Cocone (coherentSubobjectFunctor B S hS X hX F) :=
  Cocone.mk F
    { app := fun G ↦ G.obj.arrow
      naturality := fun {_ _} f ↦ Subobject.underlying_arrow f.hom }

/-- On a locally Noetherian algebraic space, the image of a coherent module in a quasi-coherent
module is coherent. -/
theorem isCoherent_imageSubobject
    [Fact (HasEtaleLocalProperty B S hS X (fun V : Scheme.{u} ↦ IsLocallyNoetherian V))]
    {M F : Modules.{u, u} B S hS X hX} (f : M ⟶ F) (hM : IsCoherent B S hS X hX M)
    (hF : F.IsQuasicoherentOnSite) :
    IsCoherent B S hS X hX ((imageSubobject f : Subobject F) : Modules.{u, u} B S hS X hX) := by
  have hker := isClosedUnderKernels_quasicoherentSheaves B S hS X hX
  have hcoker := isClosedUnderCokernels_quasicoherentSheaves B S hS X hX
  have hq : ((imageSubobject f : Subobject F) :
      Modules.{u, u} B S hS X hX).IsQuasicoherentOnSite :=
    isQuasicoherentOnSite_imageSubobject B S hS X hX hker hcoker f hM.toIsQuasicoherentOnSite hF
  have hepi : Epi (factorThruImageSubobject f) := by
    dsimp [factorThruImageSubobject]
    apply epi_comp
  exact isCoherent_of_epi_of_isQuasicoherentOnSite B S hS X hX
    (factorThruImageSubobject f) hq hM

/-- The coherent submodules of a quasi-coherent module on a locally Noetherian algebraic space form
a filtered category. -/
theorem isFiltered_coherentSubobject
    [Fact (HasEtaleLocalProperty B S hS X (fun V : Scheme.{u} ↦ IsLocallyNoetherian V))]
    (F : Modules.{u, u} B S hS X hX) [F.IsQuasicoherentOnSite] :
    IsFiltered (CoherentSubobject B S hS X hX F) := by
  classical
  let P := coherentSubobjectProperty B S hS X hX F
  refine { cocone_objs := ?_, cocone_maps := ?_, nonempty := ?_ }
  · intro A D
    have : HasBinaryBiproduct (A.1 : Modules.{u, u} B S hS X hX)
      (D.1 : Modules.{u, u} B S hS X hX) := inferInstance
    have hsum : IsCoherent B S hS X hX
        ((A.1 : Modules.{u, u} B S hS X hX) ⊞ (D.1 : Modules.{u, u} B S hS X hX)) :=
      (isCoherent.{u, u} B S hS X hX).prop_biprod A.2 D.2
    let f : (A.1 : Modules.{u, u} B S hS X hX) ⊞ (D.1 : Modules.{u, u} B S hS X hX) ⟶ F :=
      biprod.desc A.1.arrow D.1.arrow
    let I : Subobject F := imageSubobject f
    have hAle : A.1 ≤ I := by
      apply Subobject.le_of_comm (biprod.inl ≫ factorThruImageSubobject f)
      change (biprod.inl ≫ factorThruImageSubobject f) ≫ I.arrow = A.1.arrow
      rw [Category.assoc, imageSubobject_arrow_comp]
      simp [f]
    have hDle : D.1 ≤ I := by
      apply Subobject.le_of_comm (biprod.inr ≫ factorThruImageSubobject f)
      change (biprod.inr ≫ factorThruImageSubobject f) ≫ I.arrow = D.1.arrow
      rw [Category.assoc, imageSubobject_arrow_comp]
      simp [f]
    exact ⟨⟨I, isCoherent_imageSubobject B S hS X hX f hsum ‹_›⟩, P.homMk (homOfLE hAle),
      P.homMk (homOfLE hDle), trivial⟩
  · intro A D f g
    exact ⟨D, 𝟙 D, P.hom_ext (Subsingleton.elim _ _)⟩
  · have hz : IsZero ((⊥ : Subobject F) : Modules.{u, u} B S hS X hX) :=
      IsZero.of_iso (isZero_zero _) Subobject.botCoeIsoZero
    exact ⟨⟨⊥, IsCoherent.of_isZero B S hS X hX hz⟩⟩

end AlgebraicGeometry.Space

end
