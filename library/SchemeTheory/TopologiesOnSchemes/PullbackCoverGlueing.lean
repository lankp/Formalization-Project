/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Topologies/PullbackCoverGlueing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Preliminaries.CommutativeAlgebra.Flat.FaithfullyFlat.Descent
public import Preliminaries.MoreOnAlgebra.Projective.Invertible
public import SchemeTheory.Divisors.ZeroSchemeData
public import SchemeTheory.LimitsOfSchemes.AffineHom
public import SchemeTheory.LimitsOfSchemes.DescendingMorphisms.Relative
public import SchemeTheory.PropertiesOfSchemes.AmpleWire.UnitStalk
public import SchemeTheory.LimitsOfSchemes.CanonicalRestriction
public import SchemeTheory.TopologiesOnSchemes.ZariskiQuasicoherentSheaf

/-!
# Glueing of morphisms of modules given on pullbacks

## Main results

* `DCAG.AlgebraicGeometry.ModuleLimits.exists_pullback_map_eq_of_cover`: morphisms between the
  pullbacks of two modules to the members of an open covering which agree on the intersections come
  from a morphism of the modules.

## References

* [Stacks Project, Tag 01ZR](https://stacks.math.columbia.edu/tag/01ZR)
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

universe u

namespace DCAG.AlgebraicGeometry.ModuleLimits

variable {X Y Y' : Scheme.{u}}

/-- The isomorphism between restriction and pullback is compatible with a composite `l ≫ j = k` of
open immersions. -/
theorem restrictFunctorIsoPullback_comp_of_eq (l : Y' ⟶ Y) (j : Y ⟶ X) (k : Y' ⟶ X)
    (hk : l ≫ j = k) [IsOpenImmersion l] [IsOpenImmersion j] [IsOpenImmersion k]
    (M : X.Modules) :
    (restrictFunctorCongr hk).inv.app M ≫ (restrictFunctorComp l j).hom.app M ≫
        (restrictFunctor l).map ((restrictFunctorIsoPullback j).hom.app M) ≫
        (restrictFunctorIsoPullback l).hom.app ((Scheme.Modules.pullback j).obj M) ≫
        (pullbackComp l j).hom.app M ≫ (pullbackCongr hk).hom.app M =
      (restrictFunctorIsoPullback k).hom.app M := by
  have hc := NatTrans.congr_app (DCAG.Sites.restrictFunctorIsoPullback_congr hk) M
  simp only [NatTrans.comp_app] at hc
  rw [reassoc_of% (DCAG.Sites.restrictFunctorIsoPullback_comp l j M), ← hc,
    Iso.inv_hom_id_app_assoc]

/-- Let `θ` be a morphism between the pullbacks of `M` and `N` along `j`.  Its pullback along `l`
corresponds to the restriction along `l` of the corresponding morphism of restrictions. -/
theorem restrictFunctorIsoPullback_hom_app_comp_canStep (M N : X.Modules) (l : Y' ⟶ Y) (j : Y ⟶ X)
    (k : Y' ⟶ X) (hk : l ≫ j = k) [IsOpenImmersion l] [IsOpenImmersion j] [IsOpenImmersion k]
    (θ : (Scheme.Modules.pullback j).obj M ⟶ (Scheme.Modules.pullback j).obj N) :
    (restrictFunctorIsoPullback k).hom.app M ≫ canStep l j k hk θ =
      ((restrictFunctorCongr hk).inv.app M ≫ (restrictFunctorComp l j).hom.app M ≫
          (restrictFunctor l).map ((restrictFunctorIsoPullback j).hom.app M ≫ θ ≫
            (restrictFunctorIsoPullback j).inv.app N) ≫
          (restrictFunctorComp l j).inv.app N ≫ (restrictFunctorCongr hk).hom.app N) ≫
        (restrictFunctorIsoPullback k).hom.app N := by
  have hcs := canHom_comp_canStep l j k hk θ
  rw [canHom, canHom] at hcs
  simp only [Category.assoc] at hcs
  rw [← restrictFunctorIsoPullback_comp_of_eq l j k hk M,
    ← restrictFunctorIsoPullback_comp_of_eq l j k hk N]
  simp only [Category.assoc, Iso.hom_inv_id_app_assoc, Iso.inv_hom_id_app_assoc,
    ← Functor.map_comp_assoc]
  simp only [Iso.inv_hom_id_app, Category.comp_id]
  rw [Functor.map_comp, Category.assoc,
    reassoc_of% ((restrictFunctorIsoPullback l).hom.naturality θ), hcs]

variable {M N : X.Modules}

/-- The morphism of restrictions to `W` which corresponds to a morphism `θ` of pullbacks. -/
noncomputable def restrictHomOfPullbackHom (W : X.Opens)
    (θ : (Scheme.Modules.pullback W.ι).obj M ⟶ (Scheme.Modules.pullback W.ι).obj N) :
    (restrictFunctor W.ι).obj M ⟶ (restrictFunctor W.ι).obj N :=
  (restrictFunctorIsoPullback W.ι).hom.app M ≫ θ ≫ (restrictFunctorIsoPullback W.ι).inv.app N

/-- `restrictHomOfPullbackHom` is compatible with the passage to a smaller open. -/
theorem restrictHomLEComp_restrictHomOfPullbackHom {W Z : X.Opens} (h : Z ≤ W)
    (θ : (Scheme.Modules.pullback W.ι).obj M ⟶ (Scheme.Modules.pullback W.ι).obj N) :
    restrictHomLEComp h (restrictHomOfPullbackHom W θ) =
      restrictHomOfPullbackHom Z (canStep (X.homOfLE h) W.ι Z.ι (X.homOfLE_ι h) θ) := by
  simp only [restrictHomLEComp, restrictHomOfPullbackHom]
  rw [reassoc_of% (restrictFunctorIsoPullback_hom_app_comp_canStep M N (X.homOfLE h) W.ι Z.ι
      (X.homOfLE_ι h) θ), Iso.hom_inv_id_app, Category.comp_id]

/-- Let `U a` be an open covering of `X`, and `η a` a morphism between the pullbacks of `M` and `N`
to `U a`.  If `η a` and `η b` agree on some `Z a b` with `U a ⊓ U b ≤ Z a b`, there is a morphism
`M ⟶ N` whose pullbacks are the `η a`.  It is unique by `hom_ext_of_pullback_cover`. -/
theorem exists_pullback_map_eq_of_cover {ι : Type u} (U : ι → X.Opens)
    (hU : ∀ x : X, ∃ a, x ∈ U a)
    (Z : ι → ι → X.Opens) (hZ₁ : ∀ a b, Z a b ≤ U a) (hZ₂ : ∀ a b, Z a b ≤ U b)
    (hZ : ∀ a b, U a ⊓ U b ≤ Z a b)
    (η : ∀ a, (Scheme.Modules.pullback (U a).ι).obj M ⟶
      (Scheme.Modules.pullback (U a).ι).obj N)
    (hagree : ∀ a b,
      canStep (X.homOfLE (hZ₁ a b)) (U a).ι (Z a b).ι (X.homOfLE_ι (hZ₁ a b)) (η a)
        = canStep (X.homOfLE (hZ₂ a b)) (U b).ι (Z a b).ι (X.homOfLE_ι (hZ₂ a b)) (η b)) :
    ∃ φ : M ⟶ N, ∀ a, (Scheme.Modules.pullback (U a).ι).map φ = η a := by
  obtain ⟨φ, hφ⟩ := exists_restrictFunctor_map_eq_of_restrictHomLEComp U hU
    (fun a ↦ restrictHomOfPullbackHom (U a) (η a)) Z hZ₁ hZ₂ hZ fun a b ↦ by
      rw [restrictHomLEComp_restrictHomOfPullbackHom, restrictHomLEComp_restrictHomOfPullbackHom,
        hagree a b]
  refine ⟨φ, fun a ↦ ?_⟩
  rw [← cancel_epi ((restrictFunctorIsoPullback (U a).ι).hom.app M),
    ← (restrictFunctorIsoPullback (U a).ι).hom.naturality φ, hφ a, restrictHomOfPullbackHom]
  simp

end DCAG.AlgebraicGeometry.ModuleLimits

end
