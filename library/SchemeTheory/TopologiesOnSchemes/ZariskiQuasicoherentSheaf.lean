/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Topologies/ZariskiQuasicoherentSheaf.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Sites.BigZariski
public import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
public import SchemeTheory.TopologiesOnSchemes.FpqcOverSiteDichotomy
public import Mathlib.AlgebraicGeometry.Sites.SheafQuasiCompact
public import Mathlib.CategoryTheory.Sites.SubcanonicalOver
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentPullbackScheme
public import SchemeTheory.TopologiesOnSchemes.FpqcQuasicoherentSheaf

/-!
# The Zariski half of Tag 03DT

For a scheme `S` and a module `F` on it, the presheaf of Tag 03DS sends a scheme `T` over `S` to
`Γ(T, T.hom⁺F)`. This presheaf is a sheaf for the Zariski topology on `CategoryTheory.Over S`.
Consequently Tag 03DT, that it is an fpqc sheaf when `F` is quasi-coherent, reduces to
faithfully flat descent of sections over an affine base.

## Main definitions

* `DCAG.Sites.pullbackCompIso` identifies the iterated pullback of `F` along `A ⟶ Y ⟶ S` with
  its pullback along the structure morphism of `A`.
* `DCAG.Sites.overSectionsIso` is, for an arrow `g : A ⟶ Y` of `CategoryTheory.Over S` whose
  underlying morphism is an open immersion, the comparison of the restriction of `Y.hom⁺F` to the
  open image of `g` with the pullback `A.hom⁺F`.
* `DCAG.Sites.overSectionsMap` is the induced map on global sections, with its target written
  as a group of sections of `Y.hom⁺F` over an open of `Y.left`.

## Main results

* `DCAG.Sites.restrictFunctorIsoPullback_congr`: the comparison
  `AlgebraicGeometry.Scheme.Modules.restrictFunctorIsoPullback` of restriction with pullback
  carries the congruence isomorphism of `restrictFunctor` to that of `pullback`.
* `DCAG.Sites.restrictFunctorIsoPullback_comp`: **restriction along an open immersion is
  pullback, compatibly with composition.** The comparison is compatible with
  `AlgebraicGeometry.Scheme.Modules.restrictFunctorComp` and
  `AlgebraicGeometry.Scheme.Modules.pullbackComp`.

## References

* [Stacks Project, Tag 03DS](https://stacks.math.columbia.edu/tag/03DS)
* [Stacks Project, Tag 03DT](https://stacks.math.columbia.edu/tag/03DT)
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace
open Scheme.Modules

universe u

namespace DCAG.Sites

section Opens

variable {Z : Scheme.{u}}

/-- A composite of two restriction maps of a module is the restriction map between the extreme
opens. -/
public theorem presheaf_map_comp_eq (M : Z.Modules) {A B C : Z.Opens}
    (f : B ⟶ A) (g : C ⟶ B) (h : C ⟶ A) :
    M.presheaf.map f.op ≫ M.presheaf.map g.op = M.presheaf.map h.op := by
  rw [← M.presheaf.map_comp, ← op_comp]; congr 2

/-- Two composites of restriction maps of a module with the same source and target agree. -/
public theorem presheaf_map_comp_eq₂ (M : Z.Modules) {A B B' C : Z.Opens}
    (f : B ⟶ A) (g : C ⟶ B) (f' : B' ⟶ A) (g' : C ⟶ B') :
    M.presheaf.map f.op ≫ M.presheaf.map g.op = M.presheaf.map f'.op ≫ M.presheaf.map g'.op := by
  rw [presheaf_map_comp_eq M f g (g ≫ f), presheaf_map_comp_eq M f' g' (g ≫ f)]

end Opens

section Restriction

variable {W W' Z : Scheme.{u}}

/-- **The comparison of restriction along an open immersion with pullback along it carries the
unit of `restrict ⊣ pushforward` to the unit of `pullback ⊣ pushforward`.** -/
public theorem unit_restrictFunctorIsoPullback (f : W ⟶ Z) [IsOpenImmersion f] (M : Z.Modules) :
    (restrictAdjunction f).unit.app M ≫
        (pushforward f).map ((restrictFunctorIsoPullback f).hom.app M) =
      (pullbackPushforwardAdjunction f).unit.app M :=
  CategoryTheory.Adjunction.unit_leftAdjointUniq_hom_app _ _ M

/-- The unit of `restrict ⊣ pushforward` along a composite of open immersions, compared with the
composite of the two units along the factors. -/
public theorem unit_restrictFunctorComp (l : W' ⟶ W) (j : W ⟶ Z) [IsOpenImmersion l]
    [IsOpenImmersion j] (M : Z.Modules) :
    (restrictAdjunction (l ≫ j)).unit.app M ≫
        (pushforward (l ≫ j)).map ((restrictFunctorComp l j).hom.app M) =
      (restrictAdjunction j).unit.app M ≫
        (pushforward j).map ((restrictAdjunction l).unit.app ((restrictFunctor j).obj M)) ≫
        (pushforwardComp l j).hom.app ((restrictFunctor l).obj ((restrictFunctor j).obj M)) := by
  refine Scheme.Modules.hom_ext _ _ fun U ↦ ?_
  simp only [Scheme.Modules.Hom.comp_app, Scheme.Modules.pushforward_map_app,
    Scheme.Modules.restrictAdjunction_unit_app_app, Scheme.Modules.restrictFunctorComp_hom_app_app,
    Scheme.Modules.pushforwardComp_hom_app_app, Scheme.Modules.restrict_map]
  exact presheaf_map_comp_eq₂ M _ _ _ _

/-- **The unit of `(f ≫ g)⁺ ⊣ (f ≫ g)_*` is the unit of the composite adjunction**, compared
along the composition isomorphisms of pullback and pushforward. -/
public theorem unit_pullbackComp {X Y : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (M : Z.Modules) :
    ((pullbackPushforwardAdjunction g).comp (pullbackPushforwardAdjunction f)).unit.app M ≫
        (pushforward f ⋙ pushforward g).map ((pullbackComp f g).hom.app M) ≫
        (pushforwardComp f g).hom.app ((pullback (f ≫ g)).obj M) =
      (pullbackPushforwardAdjunction (f ≫ g)).unit.app M := by
  have h := CategoryTheory.unit_conjugateEquiv
    ((pullbackPushforwardAdjunction g).comp (pullbackPushforwardAdjunction f))
    (pullbackPushforwardAdjunction (f ≫ g)) (pullbackComp f g).inv M
  rw [Scheme.Modules.conjugateEquiv_pullbackComp_inv] at h
  rw [(pushforwardComp f g).hom.naturality ((pullbackComp f g).hom.app M), ← Category.assoc, h,
    Category.assoc, ← Functor.map_comp, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id]
  exact Category.comp_id _

/-- Naturality of the unit of `restrict ⊣ pushforward` in the module. -/
private theorem unit_restrictAdjunction_map (l : W' ⟶ W) [IsOpenImmersion l] {M N : W.Modules}
    (φ : M ⟶ N) :
    (restrictAdjunction l).unit.app M ≫ (pushforward l).map ((restrictFunctor l).map φ) =
      φ ≫ (restrictAdjunction l).unit.app N := by
  simp

/-- **Restriction along an open immersion is pullback, compatibly with composition.** The
comparison `restrict (l ≫ j) ≅ (l ≫ j)⁺` agrees with the composite of the comparisons for `l` and
`j` with the two composition isomorphisms. -/
public theorem restrictFunctorIsoPullback_comp (l : W' ⟶ W) (j : W ⟶ Z) [IsOpenImmersion l]
    [IsOpenImmersion j] (M : Z.Modules) :
    (restrictFunctorComp l j).hom.app M ≫
        ((restrictFunctor l).map ((restrictFunctorIsoPullback j).hom.app M) ≫
          (restrictFunctorIsoPullback l).hom.app ((pullback j).obj M) ≫
          (pullbackComp l j).hom.app M) =
      (restrictFunctorIsoPullback (l ≫ j)).hom.app M := by
  have key : (restrictAdjunction l).unit.app ((restrictFunctor j).obj M) ≫
      (pushforward l).map ((restrictFunctor l).map ((restrictFunctorIsoPullback j).hom.app M) ≫
        (restrictFunctorIsoPullback l).hom.app ((pullback j).obj M) ≫
        (pullbackComp l j).hom.app M) =
      (restrictFunctorIsoPullback j).hom.app M ≫
        ((pullbackPushforwardAdjunction l).unit.app ((pullback j).obj M) ≫
          (pushforward l).map ((pullbackComp l j).hom.app M)) := by
    rw [← unit_restrictFunctorIsoPullback l ((pullback j).obj M)]
    simp only [Functor.map_comp, Category.assoc]
    rw [reassoc_of% (unit_restrictAdjunction_map l ((restrictFunctorIsoPullback j).hom.app M))]
  refine ((restrictAdjunction (l ≫ j)).homEquiv M _).injective ?_
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit,
    unit_restrictFunctorIsoPullback (l ≫ j) M,
    Functor.map_comp, ← Category.assoc, unit_restrictFunctorComp l j M, Category.assoc,
    Category.assoc,
    ← (pushforwardComp l j).hom.naturality
      ((restrictFunctor l).map ((restrictFunctorIsoPullback j).hom.app M) ≫
        (restrictFunctorIsoPullback l).hom.app ((pullback j).obj M) ≫
        (pullbackComp l j).hom.app M),
    Functor.comp_map,
    ← Category.assoc ((pushforward j).map
      ((restrictAdjunction l).unit.app ((restrictFunctor j).obj M))),
    ← Functor.map_comp, key]
  simp only [Functor.map_comp, Category.assoc]
  rw [reassoc_of% (unit_restrictFunctorIsoPullback j M),
    ← reassoc_of% (Adjunction.comp_unit_app (adj₁ := pullbackPushforwardAdjunction j)
      (adj₂ := pullbackPushforwardAdjunction l) M)]
  exact unit_pullbackComp l j M

/-- Congruence of pullback along the reflexive equality is the identity:
`AlgebraicGeometry.Scheme.Modules.pullbackCongr` is `CategoryTheory.eqToIso`. -/
public theorem pullbackCongr_refl {X Y : Scheme.{u}} (f : Y ⟶ X) :
    pullbackCongr (rfl : f = f) = Iso.refl _ := by
  simp [Scheme.Modules.pullbackCongr]

/-- Congruence of restriction along the reflexive equality is the identity. -/
public theorem restrictFunctorCongr_refl {X Y : Scheme.{u}} (f : Y ⟶ X) [IsOpenImmersion f] :
    restrictFunctorCongr (rfl : f = f) = Iso.refl _ := by
  refine Iso.ext (NatTrans.ext (funext fun M ↦ Scheme.Modules.hom_ext _ _ fun V ↦ ?_))
  simp
  rfl

/-- **Restriction along an open immersion is pullback, compatibly with congruence.**  The
comparison of restriction with pullback carries the congruence isomorphism of
`AlgebraicGeometry.Scheme.Modules.restrictFunctor` to that of
`AlgebraicGeometry.Scheme.Modules.pullback`. -/
public theorem restrictFunctorIsoPullback_congr {X Y : Scheme.{u}} {f g : Y ⟶ X} (hf : f = g)
    [IsOpenImmersion f] [IsOpenImmersion g] :
    (restrictFunctorCongr hf).hom ≫ (restrictFunctorIsoPullback g).hom
      = (restrictFunctorIsoPullback f).hom ≫ (pullbackCongr hf).hom := by
  subst hf
  rw [restrictFunctorCongr_refl, pullbackCongr_refl]
  simp

end Restriction

section OverSections

variable {S : Scheme.{u}} (F : S.Modules)

@[simp]
public theorem pullbackCongr_rfl_hom_app {X' Y' : Scheme.{u}} (f : X' ⟶ Y') (M : Y'.Modules) :
    (pullbackCongr (rfl : f = f)).hom.app M = 𝟙 _ := rfl

@[simp]
public theorem pullbackCongr_rfl_inv_app {X' Y' : Scheme.{u}} (f : X' ⟶ Y') (M : Y'.Modules) :
    (pullbackCongr (rfl : f = f)).inv.app M = 𝟙 _ := rfl

end OverSections

end DCAG.Sites

end
