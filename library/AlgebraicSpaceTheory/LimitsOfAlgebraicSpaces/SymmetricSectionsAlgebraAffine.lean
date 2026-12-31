/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Limits/SymmetricSectionsAlgebraAffine.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.SmallEtaleCohomology
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.FinitePresentationChartSections
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.AffineCartesianAlgebraSheaf
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.AlgebraSheafImageQuasicoherent
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.SymmetricSectionsAlgebra
public import Preliminaries.CommutativeAlgebra.SymmetricAlgebra.FinitePresentation
public import Preliminaries.ModulesOnSites.Sheaf.SiteCoherenceKernels

/-!
# The symmetric algebra of a quasi-coherent module on an algebraic space, over affine charts

Let `G` be a quasi-coherent module on an algebraic space `X` and `Sym(G)` the sheafification of
`U ↦ Sym_{𝒪(U)}(G(U))`.

* Over an affine étale chart `U` its sections are `Sym_{𝒪(U)}(G(U))`.
* It is a quasi-coherent algebra.
* If `G` is of finite presentation, then so is `Sym(G)`.

## Main results

* `AlgebraicGeometry.Space.SymSections.bijective_unit_app`: over an affine étale chart the
  sheafification unit `Sym_{𝒪(U)}(G(U)) ⟶ Sym(G)(U)` is bijective.
* `AlgebraicGeometry.Space.SymSections.isQuasicoherent_algebra`: `Sym(G)` is quasi-coherent for `G`
  quasi-coherent.
* `AlgebraicGeometry.Space.SymSections.isFinitePresentation_algebra`: `Sym(G)` is of finite
  presentation for `G` quasi-coherent of finite presentation.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TensorProduct DCAG.PresheafOfModules

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {hF : IsAlgebraicSpace B S hS F}

namespace SymSections

variable (G : Modules.{u, u} B S hS F hF)

/-- Let `G` be cartesian on affine charts and `V ⟶ U` a morphism of affine étale charts. The
additive map `𝒪(V) ⊗_{𝒪(U)} Sym(G(U)) ⟶ Sym(G(V))` which sends `b ⊗ s` to `b · s|_V` is bijective.
-/
theorem bijective_baseChange_presheaf (hG : IsCartesianOnAffineCharts G)
    {U V : SmallEtale B S hS F}
    (hU : IsAffine ((SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).obj U))
    (hV : IsAffine ((SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).obj V))
    (f : V ⟶ U)
    (Ψ : letI := ((structurePresheaf B S hS F ⋙ forget₂ CommRingCat RingCat).map f.op).hom.toAlgebra
      (structurePresheaf B S hS F ⋙ forget₂ CommRingCat RingCat).obj (op V)
        ⊗[(structurePresheaf B S hS F ⋙ forget₂ CommRingCat RingCat).obj (op U)]
        SymmetricAlgebra ((structurePresheaf B S hS F ⋙ forget₂ CommRingCat RingCat).obj (op U))
          ((commRingSections G).obj (op U)) →+
      SymmetricAlgebra ((structurePresheaf B S hS F ⋙ forget₂ CommRingCat RingCat).obj (op V))
        ((commRingSections G).obj (op V)))
    (hΨ : letI :=
        ((structurePresheaf B S hS F ⋙ forget₂ CommRingCat RingCat).map f.op).hom.toAlgebra
      ∀ (b : (structurePresheaf B S hS F ⋙ forget₂ CommRingCat RingCat).obj (op V))
        (s : SymmetricAlgebra
          ((structurePresheaf B S hS F ⋙ forget₂ CommRingCat RingCat).obj (op U))
          ((commRingSections G).obj (op U))),
        Ψ (b ⊗ₜ s) = (PresheafOfModules.toSymAlg (commRingSections G)).app (op V) b *
          (presheaf G).map f.op s) :
    Function.Bijective Ψ :=
  SymmetricAlgebra.bijective_of_bijective_baseChange _ ((commRingSections G).restrictₛₗ f.op)
    ⟨(sectionsBaseChange G f).toAddMonoidHom, fun b m ↦ sectionsBaseChange_tmul G f b m,
      hG U V hU hV f⟩ Ψ hΨ

/-- The symmetric algebra presheaf is cartesian on affine charts. -/
theorem isAffineCartesian (hG : IsCartesianOnAffineCharts G) :
    AffineCartesian.IsAffineCartesian (presheaf G)
      (PresheafOfModules.toSymAlg (commRingSections G)) :=
  fun _ _ hU hV f ↦ bijective_baseChange_presheaf G hG hU hV f
    (restrictionBaseChange.{u + 1, u, u, u}
      (AffineCartesian.sectionsModule (presheaf G)
        (PresheafOfModules.toSymAlg (commRingSections G)))
        f.op).hom.toAddMonoidHom
    (fun b s ↦ restrictionBaseChange_tmul.{u + 1, u, u, u}
      (AffineCartesian.sectionsModule (presheaf G)
        (PresheafOfModules.toSymAlg (commRingSections G))) f.op b s)

/-- Over an affine étale chart the sheafification unit `Sym_{𝒪(U)}(G(U)) ⟶ Sym(G)(U)` is bijective.
-/
theorem bijective_unit_app (hG : IsCartesianOnAffineCharts G) (U : SmallEtale B S hS F)
    (hU : IsAffine (chartScheme U)) : Function.Bijective ((unit G).app (op U)) :=
  AffineCartesian.bijective_toSheafify_app hF (isAffineCartesian G hG) U hU

/-- `Sym(G)` is quasi-coherent for `G` quasi-coherent. -/
theorem isQuasicoherent_algebra (hG : G.IsQuasicoherentOnSite) : (algebra G).IsQuasicoherent :=
  AffineCartesian.isQuasicoherent_algebra hF
    (isAffineCartesian G (isCartesianOnAffineCharts_of_isQuasicoherentOnSite B S hS F hF G hG))

/-- `Sym(G)` is of finite presentation for `G` quasi-coherent of finite presentation. -/
theorem isFinitePresentation_algebra (hG : G.IsQuasicoherentOnSite)
    (hfp : SheafOfModules.IsFinitePresentationOnSite G) : (algebra G).IsFinitePresentation := by
  intro U hU
  have hcart := isCartesianOnAffineCharts_of_isQuasicoherentOnSite B S hS F hF G hG
  have hb := bijective_unit_app G hcart U hU
  have hM : Module.FinitePresentation
      ((structurePresheaf B S hS F ⋙ forget₂ CommRingCat RingCat).obj (op U))
      ((commRingSections G).obj (op U)) :=
    module_finitePresentation_sections_of_isFinitePresentationOnSite G hG hfp U hU
  have h1 : (algebraMap ((structurePresheaf B S hS F ⋙ forget₂ CommRingCat RingCat).obj (op U))
      (SymmetricAlgebra ((structurePresheaf B S hS F ⋙ forget₂ CommRingCat RingCat).obj (op U))
        ((commRingSections G).obj (op U)))).FinitePresentation :=
    RingHom.finitePresentation_algebraMap.mpr (DCAG.SymAlg.finitePresentation _ _)
  have h2 : ((unit G).app (op U)).hom.FinitePresentation :=
    RingHom.FinitePresentation.of_surjective _ hb.2
      (by rw [(RingHom.injective_iff_ker_eq_bot _).mp hb.1]; exact Submodule.fg_bot)
  exact h2.comp h1

end SymSections

end AlgebraicGeometry.Space

end
