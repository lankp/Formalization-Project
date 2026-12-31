/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ChartTransNonNested/TwistSectionOn.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.ProjInclusionDegreeSection.Unit
public import SchemeTheory.ConstructionsOfSchemes.ProjTwistTheta.DegreeSection

/-!
# Pullback of sections over an open

Let `f : X ⟶ Y` be a morphism of schemes and `M` an `𝒪_Y`-module. A section of `M` over an open `T`
pulls back to a section of `f^* M` over `f⁻¹ T`. The isomorphisms for composites, equal morphisms
and the identity are compatible with this pullback.

## Main definitions

* `pullbackSectionOn`: the pullback along `f` of a section of `M` over an open `T`, as a section of
  `f^* M` over `f ⁻¹ᵁ T`.

## Main results

* `pullbackSectionOn_eq_restrictIso`: for an open immersion, the pullback of a section corresponds
  to its restriction.
* `pullbackComp_inv_pullbackSectionOn`: the isomorphism `(f ≫ g)^* M ≅ f^* (g^* M)` carries the
  pullback of a section along `f ≫ g` to its pullback along `g` and then along `f`.
* `unit_comp_map_pullbackCongr_hom`: for equal morphisms, the unit of the adjunction of the first
  followed by the isomorphism of the pullbacks is the unit of the second followed by the isomorphism
  of the pushforwards.
* `unit_comp_map_pullbackCongr_inv`: for equal morphisms, the unit of the adjunction of the second
  followed by the isomorphism of the pullbacks is the unit of the first followed by the isomorphism
  of the pushforwards.
* `unit_comp_map_pullbackComp_inv`: the unit of the adjunction of a composite, followed by the
  isomorphism `(f ≫ g)^* M ≅ f^* (g^* M)`, is the unit of the composite of the two adjunctions.
* `unit_comp_map_pullbackId_hom`: the unit of the adjunction of the identity, followed by the
  isomorphism `(𝟙 W)^* M ≅ M`, is the identity.

## References

* [Stacks Project, Tag 01MY](https://stacks.math.columbia.edu/tag/01MY)
* [Stacks Project, Tag 01NO](https://stacks.math.columbia.edu/tag/01NO)
-/

@[expose] public noncomputable section

open AlgebraicGeometry HomogeneousIdeal HomogeneousLocalization TopologicalSpace CategoryTheory
open Opposite
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open DCAG.AlgebraicGeometry.ProjShared DCAG.AlgebraicGeometry.ProjTwistChain
open DCAG.AlgebraicGeometry.ProjTwistSections DCAG.AlgebraicGeometry.ProjTwistCompare

namespace DCAG.AlgebraicGeometry.PullbackUnit

universe u

variable {X Y Z : Scheme.{u}}

/-- The pullback along `f` of a section of `M` over an open `T`, as a section of `f^* M` over `f ⁻¹ᵁ
T`. -/
def pullbackSectionOn (f : X ⟶ Y) (M : Y.Modules) (T : Y.Opens)
    (s : M.val.obj (op T)) :
    ((Scheme.Modules.pullback f).obj M).val.obj (op (f ⁻¹ᵁ T)) :=
  ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).val.app (op T) s

/-- The pullback of a multiple of a section is the pullback of the scalar times the pullback of the
section. -/
theorem pullbackSectionOn_smul (f : X ⟶ Y) (F : Y.Modules) (T : Y.Opens) (r : Γ(Y, T))
    (t : Γ(F, T)) :
    pullbackSectionOn f F T (r • t) =
      f.app T r • (show Γ((Scheme.Modules.pullback f).obj F, f ⁻¹ᵁ T) from
        pullbackSectionOn f F T t) :=
  Scheme.Modules.Hom.app_smul _ r t

/-- Pullback of sections commutes with restriction. -/
theorem pullbackSectionOn_res (f : X ⟶ Y) (F : Y.Modules) {T T' : Y.Opens} (h : T' ≤ T)
    (t : Γ(F, T)) :
    pullbackSectionOn f F T' (F.presheaf.map (homOfLE h).op t) =
      ((Scheme.Modules.pullback f).obj F).presheaf.map
        (homOfLE (show f ⁻¹ᵁ T' ≤ f ⁻¹ᵁ T from ((Opens.map f.base).map (homOfLE h)).le)).op
        (pullbackSectionOn f F T t) :=
  PresheafOfModules.naturality_apply
    ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app F).val (homOfLE h).op t

/-- For an open immersion `g`, the pullback of a section corresponds to its restriction under the
isomorphism of the restriction of `M` with `g^* M`. -/
theorem pullbackSectionOn_eq_restrictIso (g : X ⟶ Y) [IsOpenImmersion g] (M : Y.Modules)
    (T : Y.Opens) (t : M.val.obj (op T)) :
    pullbackSectionOn g M T t =
      ((Scheme.Modules.restrictFunctorIsoPullback g).hom.app M).val.app (op (g ⁻¹ᵁ T))
        (((Scheme.Modules.restrictAdjunction g).unit.app M).val.app (op T) t) :=
  (congrArg (fun ρ : M ⟶ (Scheme.Modules.pushforward g).obj
      ((Scheme.Modules.pullback g).obj M) ↦ ρ.val.app (op T) t)
    (ProjTwistTheta.restrictUnit_comp_map_restrictFunctorIsoPullback
      g M)).symm

/-- The isomorphism `(f ≫ g)^* M ≅ f^* (g^* M)` carries the pullback of a section along `f ≫ g` to
its pullback along `g` and then along `f`. -/
theorem pullbackComp_inv_pullbackSectionOn (f : X ⟶ Y) (g : Y ⟶ Z) (M : Z.Modules)
    (T : Z.Opens) (s : M.val.obj (op T)) :
    ((Scheme.Modules.pullbackComp f g).inv.app M).val.app (op ((f ≫ g) ⁻¹ᵁ T))
        (pullbackSectionOn (f ≫ g) M T s) =
      pullbackSectionOn f ((Scheme.Modules.pullback g).obj M) (g ⁻¹ᵁ T)
        (pullbackSectionOn g M T s) := by
  have h := unit_conjugateEquiv
    ((Scheme.Modules.pullbackPushforwardAdjunction g).comp
      (Scheme.Modules.pullbackPushforwardAdjunction f))
    (Scheme.Modules.pullbackPushforwardAdjunction (f ≫ g))
    (Scheme.Modules.pullbackComp f g).inv M
  rw [Scheme.Modules.conjugateEquiv_pullbackComp_inv, Adjunction.comp_unit_app] at h
  exact (val_app_congr h _ s).symm

/-! ### The isomorphism of the pullbacks along equal morphisms -/

/-- For equal morphisms, the unit of the adjunction of the first followed by the isomorphism of the
pullbacks is the unit of the second followed by the isomorphism of the pushforwards. -/
theorem unit_comp_map_pullbackCongr_hom {f g : X ⟶ Y} (hf : f = g) (M : Y.Modules) :
    (Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M ≫
        (Scheme.Modules.pushforward f).map ((Scheme.Modules.pullbackCongr hf).hom.app M) =
      (Scheme.Modules.pullbackPushforwardAdjunction g).unit.app M ≫
        (Scheme.Modules.pushforwardCongr hf).inv.app ((Scheme.Modules.pullback g).obj M) := by
  subst hf
  aesop_cat

/-- For equal morphisms, the unit of the adjunction of the second followed by the isomorphism of the
pullbacks is the unit of the first followed by the isomorphism of the pushforwards. -/
theorem unit_comp_map_pullbackCongr_inv {f g : X ⟶ Y} (hf : f = g) (M : Y.Modules) :
    (Scheme.Modules.pullbackPushforwardAdjunction g).unit.app M ≫
        (Scheme.Modules.pushforward g).map ((Scheme.Modules.pullbackCongr hf).inv.app M) =
      (Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M ≫
        (Scheme.Modules.pushforwardCongr hf).hom.app ((Scheme.Modules.pullback f).obj M) := by
  subst hf
  aesop_cat

/-- The unit of the adjunction of a composite, followed by the isomorphism `(f ≫ g)^* M ≅ f^* (g^*
M)`, is the unit of the composite of the two adjunctions. -/
theorem unit_comp_map_pullbackComp_inv (f : X ⟶ Y) (g : Y ⟶ Z) (M : Z.Modules) :
    (Scheme.Modules.pullbackPushforwardAdjunction (f ≫ g)).unit.app M ≫
        (Scheme.Modules.pushforward (f ≫ g)).map
          ((Scheme.Modules.pullbackComp f g).inv.app M) =
      ((Scheme.Modules.pullbackPushforwardAdjunction g).comp
        (Scheme.Modules.pullbackPushforwardAdjunction f)).unit.app M := by
  have h := unit_conjugateEquiv
    ((Scheme.Modules.pullbackPushforwardAdjunction g).comp
      (Scheme.Modules.pullbackPushforwardAdjunction f))
    (Scheme.Modules.pullbackPushforwardAdjunction (f ≫ g))
    (Scheme.Modules.pullbackComp f g).inv M
  rw [Scheme.Modules.conjugateEquiv_pullbackComp_inv] at h
  exact h.symm

/-- The unit of the adjunction of the identity, followed by the isomorphism `(𝟙 W)^* M ≅ M`, is the
identity. -/
theorem unit_comp_map_pullbackId_hom (W : Scheme.{u}) (M : W.Modules) :
    (Scheme.Modules.pullbackPushforwardAdjunction (𝟙 W)).unit.app M ≫
        (Scheme.Modules.pushforward (𝟙 W)).map
          ((Scheme.Modules.pullbackId W).hom.app M) =
      (Adjunction.id (C := W.Modules)).unit.app M := by
  have h := unit_conjugateEquiv (Adjunction.id)
    (Scheme.Modules.pullbackPushforwardAdjunction (𝟙 W))
    (Scheme.Modules.pullbackId W).hom M
  rw [Scheme.Modules.conjugateEquiv_pullbackId_hom] at h
  exact h.symm

end DCAG.AlgebraicGeometry.PullbackUnit

end
