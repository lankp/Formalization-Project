/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AffineAlgebraEquivalence2/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.SitesAndSheaves.SmallSiteSheafification
public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite
public import Preliminaries.ModulesOnSites.Differentials
public import SchemeTheory.MorphismsOfSchemes.AffineAlgebraEquivalence.Basic
public import SchemeTheory.MorphismsOfSchemes.AffineQcohPushforward.Basic

/-!
# The quasi-coherent algebra of an affine morphism

For an affine morphism `f : X ⟶ S` the sheaf of algebras `f_* 𝒪_X` is quasi-coherent.

## Main definitions

* `DCAG.AffineAlgebraEquivalence.affineQuasicoherentPushforwardFunctor`: the functor `X ↦ f_* 𝒪_X`
  from schemes affine over `S` to quasi-coherent `𝒪_S`-algebras.

## Main results

* `DCAG.AffineAlgebraEquivalence.isQuasicoherent_pushforwardAlgebra`: the algebra `f_* 𝒪_X` of an
  affine morphism is quasi-coherent.

## References

* [Stacks Project, Tag 01SA](https://stacks.math.columbia.edu/tag/01SA)
* [Stacks Project, Tag 02KG](https://stacks.math.columbia.edu/tag/02KG)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open DCAG.AlgebraicGeometry.AffineQcohPushforward

universe u

namespace DCAG.AffineAlgebraEquivalence

/-! ### Quasi-coherence of the pushed-forward structure sheaf -/

/-- The sheaf of algebras `f_* 𝒪_X` of an affine morphism `f : X ⟶ S` is quasi-coherent. -/
theorem isQuasicoherent_pushforwardAlgebra {X S : Scheme.{u}} (f : X ⟶ S)
    [IsAffineHom f] :
    DCAG.RelativeSpec.AlgebraSheaf.IsQuasicoherent (pushforwardAlgebra f) :=
  isQuasicoherent_restrictScalars_pushforwardRing f

/-- The contravariant functor `X ↦ f_* 𝒪_X` from schemes affine over `S` to quasi-coherent
`𝒪_S`-algebras. -/
noncomputable def affineQuasicoherentPushforwardFunctor (S : Scheme.{u}) :
    (AffineOver S)ᵒᵖ ⥤ QuasicoherentAlgebra S :=
  ObjectProperty.lift _ (affinePushforwardAlgebraFunctor S) fun X ↦
    letI := X.unop.property
    isQuasicoherent_pushforwardAlgebra X.unop.obj.hom

/-- The functor to quasi-coherent algebras, followed by the inclusion into all algebras, is `X ↦ f_*
𝒪_X`. -/
noncomputable def affineQuasicoherentPushforwardFunctorCompι (S : Scheme.{u}) :
    affineQuasicoherentPushforwardFunctor S ⋙ (IsQuasicoherentAlgebra S).ι ≅
      affinePushforwardAlgebraFunctor S :=
  ObjectProperty.liftCompιIso _ _ _

end DCAG.AffineAlgebraEquivalence
