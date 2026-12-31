/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/QcohCoalgebraTransfer.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.Descent.AffineQuasicoherentHoms
public import SchemeTheory.Descent.DescentBaseChangeMate

/-!
# Descent of morphisms of quasi-coherent modules along a faithfully flat ring map

Let $\varphi : R \to S$ be a faithfully flat map of commutative rings. For quasi-coherent modules
$M$ and $N$ on $\operatorname{Spec} R$, morphisms $M \to N$ correspond to morphisms of the
associated descent data on $\operatorname{Spec} S$.

## Main definitions

* `DCAG.Descent.coalgebraHomPullbackQcoh`: a morphism of coalgebras in all sheaves of modules
  between quasi-coherent modules, as a morphism of coalgebras in quasi-coherent modules.

## Main results

* `DCAG.Descent.bijective_comparison_map_pullbackPushforward_specMap`: the comparison functor of the
  adjunction between pullback and pushforward is bijective on morphisms of quasi-coherent modules.
* `DCAG.Descent.bijective_toDescentData_map_specMap`: descent of morphisms.

## References

* [Stacks Project, Tag 023S](https://stacks.math.columbia.edu/tag/023S)
* [Stacks Project, Tag 023T](https://stacks.math.columbia.edu/tag/023T)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open scoped TensorProduct

universe t u

namespace DCAG.Descent

variable {R S : CommRingCat.{u}} (φ : R ⟶ S)

/-- A morphism between quasi-coherent modules of coalgebras for the comonad of pullback and
pushforward on all sheaves of modules, as a morphism of coalgebras for the comonad on quasi-coherent
modules. -/
noncomputable def coalgebraHomPullbackQcoh
    {M N : (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf).FullSubcategory}
    (g : (Comonad.comparison
        (Scheme.Modules.pullbackPushforwardAdjunction (Spec.map φ))).obj M.obj ⟶
      (Comonad.comparison
        (Scheme.Modules.pullbackPushforwardAdjunction (Spec.map φ))).obj N.obj) :
    (Comonad.comparison (pullbackQcohAdjunction φ)).obj M ⟶
      (Comonad.comparison (pullbackQcohAdjunction φ)).obj N where
  f := ObjectProperty.homMk g.f
  h := by
    apply ObjectProperty.hom_ext
    change (Scheme.Modules.pullback (Spec.map φ)).map
          ((pullbackQcohAdjunction φ).unit.app M).hom ≫
        (Scheme.Modules.pullbackPushforwardAdjunction
          (Spec.map φ)).toComonad.toFunctor.map g.f =
      g.f ≫ (Scheme.Modules.pullback (Spec.map φ)).map
        ((pullbackQcohAdjunction φ).unit.app N).hom
    rw [unit_pullbackQcohAdjunction_app_hom, unit_pullbackQcohAdjunction_app_hom]
    exact g.h

/-- The morphism of sheaves of modules underlying `coalgebraHomPullbackQcoh φ g` is `g.f`. -/
@[simp]
lemma coalgebraHomPullbackQcoh_f_hom
    {M N : (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf).FullSubcategory}
    (g : (Comonad.comparison
        (Scheme.Modules.pullbackPushforwardAdjunction (Spec.map φ))).obj M.obj ⟶
      (Comonad.comparison
        (Scheme.Modules.pullbackPushforwardAdjunction (Spec.map φ))).obj N.obj) :
    (coalgebraHomPullbackQcoh φ g).f.hom = g.f :=
  rfl

/-- For a faithfully flat map `φ` and quasi-coherent modules `M` and `N` on `Spec R`, the comparison
functor of the adjunction between pullback and pushforward along `Spec.map φ` is bijective on
`M ⟶ N`. -/
theorem bijective_comparison_map_pullbackPushforward_specMap (hφ : φ.hom.FaithfullyFlat)
    (M N : (Spec R).Modules) [M.IsQuasicoherent] [N.IsQuasicoherent] :
    Function.Bijective ((Comonad.comparison
      (Scheme.Modules.pullbackPushforwardAdjunction (Spec.map φ))).map : (M ⟶ N) → _) := by
  have hb := bijective_comparison_map_pullbackQcoh φ hφ
    (M := ⟨M, ‹M.IsQuasicoherent›⟩) (N := ⟨N, ‹N.IsQuasicoherent›⟩)
  refine ⟨fun α α' hα ↦ congrArg InducedCategory.Hom.hom (hb.1 (Comonad.Coalgebra.Hom.ext
    (ObjectProperty.hom_ext _ (congrArg Comonad.Coalgebra.Hom.f hα)))), fun g ↦ ?_⟩
  obtain ⟨β, hβ⟩ := hb.2 (coalgebraHomPullbackQcoh φ g)
  exact ⟨β.hom, Comonad.Coalgebra.Hom.ext
    (congrArg InducedCategory.Hom.hom (congrArg Comonad.Coalgebra.Hom.f hβ))⟩

/-- The version of `bijective_toDescentData_map_specMap` for a given pushout `P` of `φ` with
itself. -/
theorem bijective_toDescentData_map_specMap_of_isPushout {P : CommRingCat.{u}} {ψ₁ ψ₂ : S ⟶ P}
    (hφ : φ.hom.FaithfullyFlat) (hpc : IsPushout φ φ ψ₁ ψ₂)
    (hp : MilnorPatching.IsPushoutSquare φ.hom φ.hom ψ₂.hom ψ₁.hom
      (by rw [← CommRingCat.hom_comp, ← CommRingCat.hom_comp, hpc.w]))
    {ι : Type t} [Unique ι] (M N : (Spec R).Modules)
    [M.IsQuasicoherent] [N.IsQuasicoherent] :
    Function.Bijective ((modulePullbackPseudofunctor.toDescentData
      (fun _ : ι ↦ Spec.map φ)).map : (M ⟶ N) → _) := by
  have hq : ((modulePullbackPseudofunctor.map
      (Spec.map φ).op.toLoc).toFunctor.obj N).IsQuasicoherent :=
    isQuasicoherent_pullback_specMap φ N
  have hiso := AlgebraicGeometry.ModuleDescentBaseChange.isIso_descentBaseChange_specMap hpc hp
    ((modulePullbackPseudofunctor.map (Spec.map φ).op.toLoc).toFunctor.obj N)
  exact Pseudofunctor.bijective_toDescentData_map_of_bijective_comparison_map
    (AlgebraicGeometry.ModuleDescentBaseChange.specChosenPullback hpc)
    (Scheme.Modules.pullbackPushforwardAdjunction (Spec.map φ))
    (Scheme.Modules.pullbackPushforwardAdjunction
      (AlgebraicGeometry.ModuleDescentBaseChange.specChosenPullback hpc).p₁)
    inferInstance (bijective_comparison_map_pullbackPushforward_specMap φ hφ M N)

/-- Let `φ : R ⟶ S` be faithfully flat and let `M` and `N` be quasi-coherent modules on `Spec R`.
Pullback is a bijection from the morphisms `M ⟶ N` to the morphisms of the associated descent data
on `Spec S`. -/
theorem bijective_toDescentData_map_specMap (hφ : φ.hom.FaithfullyFlat) {ι : Type t} [Unique ι]
    (M N : (Spec R).Modules) [M.IsQuasicoherent] [N.IsQuasicoherent] :
    Function.Bijective ((modulePullbackPseudofunctor.toDescentData
      (fun _ : ι ↦ Spec.map φ)).map : (M ⟶ N) → _) := by
  let _ : Algebra R S := φ.hom.toAlgebra
  have hpc : IsPushout φ φ
      (CommRingCat.ofHom (Algebra.TensorProduct.includeRight.toRingHom : S →+* S ⊗[R] S))
      (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom : S →+* S ⊗[R] S)) := by
    have h := (CommRingCat.isPushout_tensorProduct R S S).flip
    rwa [RingHom.algebraMap_toAlgebra, CommRingCat.ofHom_hom] at h
  exact bijective_toDescentData_map_specMap_of_isPushout φ hφ hpc
    MilnorPatching.tensorPushout M N

end DCAG.Descent
