/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/IntegralMorphismDirectedLimit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, documentation, imports and
proofs revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.IntegralAlgebraFiniteColimit
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.IntegralFiniteSystemFixedOnOpen
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.IntegralLimitFinitePresentationFixedOnOpen
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.AffineOfUniversallyClosedSurjection
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteMorphismSeparated
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.IntegralDirectImageAlgebra
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.RelativeSpecFiniteFinitePresentation

/-!
# An integral morphism is a directed limit of finite morphisms of finite presentation

Let `f : X ⟶ Y` be an integral morphism of algebraic spaces over `S` with `Y` quasi-compact and
quasi-separated. Then `X` is a directed limit of algebraic spaces finite and of finite presentation
over `Y`.

## Main definitions

* `AlgebraicGeometry.Space.IntegralFiniteSystem.ofIsColimit`: the relative spectra of a directed
  system of algebras, finite and of finite presentation, with colimit `f_* 𝒪_X`.
* `AlgebraicGeometry.Space.integralFiniteSystemOfIsIntegralHom`: an integral morphism `f : X ⟶ Y` of
  algebraic spaces over `S`, with `Y` quasi-compact and quasi-separated, presents `X` as a directed
  limit `X = lim X_i` of algebraic spaces `X_i` finite and of finite presentation over `Y`.

## Main results

* `AlgebraicGeometry.Space.exists_isColimit_pushforwardAlgebra_of_isIntegralHom`: [Stacks Project,
  Tag 082C] for `f_* 𝒪_X`. For an integral morphism `f : X ⟶ Y` of algebraic spaces with `Y`
  quasi-compact and quasi-separated, the direct image `f_* 𝒪_X` is the colimit of a system, over a
  nonempty directed preorder, of quasi-coherent `𝒪_Y`-algebras which are finite and of finite
  presentation.

## References

* [Stacks Project, Tag 09YA](https://stacks.math.columbia.edu/tag/09YA)
* [Stacks Project, Tag 082C](https://stacks.math.columbia.edu/tag/082C)
* [Stacks Project, Tag 081W](https://stacks.math.columbia.edu/tag/081W)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- [Stacks Project, Tag 082C] for `f_* 𝒪_X`. For an integral morphism `f : X ⟶ Y` of algebraic
spaces with `Y` quasi-compact and quasi-separated, the direct image `f_* 𝒪_X` is the colimit of a
system, over a nonempty directed preorder, of quasi-coherent `𝒪_Y`-algebras which are finite and of
finite presentation. -/
theorem exists_isColimit_pushforwardAlgebra_of_isIntegralHom (f : X ⟶ Y)
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y)
    (hf : IsIntegralHom B S hS f) (hYqc : IsQuasiCompactSpace B S hS Y)
    (hYqs : IsAbsolutelyQuasiSeparated B S hS Y) :
    ∃ (I : Type u) (_ : Preorder I) (_ : Nonempty I) (_ : IsDirected I (· ≤ ·))
      (D : I ⥤ AlgebraSheaf.{u, u} B S hS Y hY)
      (t : D ⟶ (Functor.const I).obj (pushforwardAlgebra B S hS
        (Over.mk (ObjectProperty.homMk (P := IsAlgebraicSpace B S hS)
          (X := (⟨X, hX⟩ : AlgebraicSpaces B S hS)) (Y := ⟨Y, hY⟩) f))))
      (_ : IsColimit (Cocone.mk _ t)),
      ∀ i, (D.obj i).IsQuasicoherent ∧ (D.obj i).IsFinite ∧ (D.obj i).IsFinitePresentation := by
  let fa : (⟨X, hX⟩ : AlgebraicSpaces B S hS) ⟶ ⟨Y, hY⟩ := ObjectProperty.homMk f
  have haff : IsAffineHom B S hS f := isAffineHom_of_isIntegralHom f hf
  have hA : (pushforwardAlgebra B S hS (Over.mk fa)).IsQuasicoherent :=
    isQuasicoherent_pushforwardAlgebra_of_qcqs B S hS fa
      (isQuasiCompact_of_isAffineHom B S hS f hX hY haff)
      (isQuasiSeparated_of_isAffineHom B S hS f hX hY haff)
  exact (isFiltered_isColimit_finiteSubalgebra_and_exists_directed_finite B S hS
    Y hY hYqc hYqs _ hA (isIntegral_pushforwardAlgebra_of_isIntegralHom B S hS fa hf)).2

variable {B S hS} in
/-- Let `f : X ⟶ Y` be an affine morphism of algebraic spaces and `𝒜_i` a directed system of
quasi-coherent `𝒪_Y`-algebras with colimit `f_* 𝒪_X`. Then `X` is the limit of the relative spectra
of the `𝒜_i`. -/
def isLimitToRelativeSpecPointsCone {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)
    (hf : IsAffineHom B S hS f.hom) {I : Type u} [Preorder I] [Nonempty I] [IsDirected I (· ≤ ·)]
    {D : I ⥤ AlgebraSheaf.{u, u} B S hS Y.1 Y.2}
    (t : D ⟶ (Functor.const I).obj (pushforwardAlgebra B S hS (Over.mk f)))
    (ht : IsColimit (Cocone.mk _ t)) : IsLimit (toRelativeSpecPointsCone B S hS f t) :=
  have : IsFiltered I := isFiltered_of_directed_le_nonempty I
  have : IsConnected I := IsFiltered.isConnected I
  have := isIso_toRelativeSpecPoints B S hS (f := f) hf
  (isLimitMapConeRelativeSpecPointsFunctor B S hS ht).ofIsoLimit
    (Cone.ext (asIso (toRelativeSpecPoints B S hS f)).symm fun j ↦
      (IsIso.inv_hom_id_assoc (toRelativeSpecPoints B S hS f)
        (relativeSpecPointsMap B S hS (t.app j.unop))).symm)

variable {B S hS} in
/-- Let `f : X ⟶ Y` be an affine morphism of algebraic spaces and `𝒜_i` a directed system, with
colimit `f_* 𝒪_X`, of quasi-coherent `𝒪_Y`-algebras which are finite and of finite presentation.
Their relative spectra present `X` as a directed limit of algebraic spaces finite and of finite
presentation over `Y`. -/
def IntegralFiniteSystem.ofIsColimit {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)
    (hf : IsAffineHom B S hS f.hom) {I : Type u} [Preorder I] [Nonempty I] [IsDirected I (· ≤ ·)]
    {D : I ⥤ AlgebraSheaf.{u, u} B S hS Y.1 Y.2}
    (t : D ⟶ (Functor.const I).obj (pushforwardAlgebra B S hS (Over.mk f)))
    (ht : IsColimit (Cocone.mk _ t))
    (hD : ∀ i, (D.obj i).IsQuasicoherent ∧ (D.obj i).IsFinite ∧ (D.obj i).IsFinitePresentation) :
    IntegralFiniteSystem B S hS f.hom :=
  have h (i : I) := isAlgebraicSpace_isFinite_isFinitePresentation_relativeSpecPointsπ B S hS
    (D.obj i) (hD i).1 (hD i).2.1 (hD i).2.2
  { indexType := I
    diagram := D.op ⋙ relativeSpecPointsFunctor B S hS Y
    structureMap := relativeSpecPointsπNatTrans B S hS (Y := Y) D
    limitCone := (toRelativeSpecPointsCone B S hS f t).π
    compatible i := ((Category.assoc _ _ _).trans
      ((congrArg (toRelativeSpecPoints B S hS f ≫ ·)
        (relativeSpecPointsMap_comp_π B S hS (t.app i.unop))).trans
          (toRelativeSpecPoints_comp_π B S hS f))).symm
    isLimit := isLimitToRelativeSpecPointsCone f hf t ht
    stageAlgebraicSpace i := (h i.unop).1
    stageFinite i := (h i.unop).2.1
    stageFinitePresentation i := (h i.unop).2.2 }

/-- An integral morphism `f : X ⟶ Y` of algebraic spaces over `S`, with `Y` quasi-compact and
quasi-separated, presents `X` as a directed limit `X = lim X_i` of algebraic spaces `X_i` finite and
of finite presentation over `Y`. -/
@[stacks 09YA]
def integralFiniteSystemOfIsIntegralHom (f : X ⟶ Y) (hX : IsAlgebraicSpace B S hS X)
    (hY : IsAlgebraicSpace B S hS Y) (hf : IsIntegralHom B S hS f)
    (hYqc : IsQuasiCompactSpace B S hS Y)
    (hYqs : IsAbsolutelyQuasiSeparated B S hS Y) :
    IntegralFiniteSystem B S hS f :=
  Classical.choice <| by
    obtain ⟨I, _, _, _, D, t, ht, hD⟩ :=
      exists_isColimit_pushforwardAlgebra_of_isIntegralHom B S hS f hX hY hf hYqc hYqs
    let fa : (⟨X, hX⟩ : AlgebraicSpaces B S hS) ⟶ ⟨Y, hY⟩ := ObjectProperty.homMk f
    exact ⟨.ofIsColimit fa (isAffineHom_of_isIntegralHom f hf) t ht hD⟩

end AlgebraicGeometry.Space

end
