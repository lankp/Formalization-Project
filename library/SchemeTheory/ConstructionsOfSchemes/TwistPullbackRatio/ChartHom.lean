/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/TwistPullbackRatio/ChartHom.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.HomogeneousLocalization.DegreeZero.AtPrime
public import Preliminaries.CommutativeAlgebra.HomogeneousLocalization.BaseAlgebra
public import SchemeTheory.ConstructionsOfSchemes.ChartTransNonNested.TwistSectionOn
public import SchemeTheory.ConstructionsOfSchemes.ProjAwayChartFactor.Forward
public import SchemeTheory.ConstructionsOfSchemes.TwistPullbackRatio.Basic
public import SchemeTheory.Schemes.PullbackSections.Affine

/-!
# The ratio of the pullbacks of two sections of `𝒪(1)`

Let `p` and `q` be elements of degree one of a graded ring `𝒮` and `g` a morphism to `Proj 𝒮` with
image in `D₊(q)`. The pullback of the section `p` of `𝒪(1)` is the pullback of the function `p / q`
times the pullback of the section `q`.

## Main results

* `pullbackSection_smul`: the pullback of a multiple of a section is the pullback of the scalar
  times the pullback of the section.
* `pullbackSection_res`: restriction from `U` to `U'` followed by pullback to `V ≤ f⁻¹U'` is
  pullback from `U` to `V`.
* `pullbackSection_degreeSection_eq_smul`: let `p` and `q` have degree one and let `g` be a morphism
  to `Proj 𝒮` with image in `D₊(q)`. The pullback of the section `p` of `𝒪(1)` is the image of `p /
  q` times the pullback of the section `q`.

## References

* [Stacks Project, Tag 01MP](https://stacks.math.columbia.edu/tag/01MP)
* [Stacks Project, Tag 01NA](https://stacks.math.columbia.edu/tag/01NA)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite
open AlgebraicGeometry
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open DCAG.AlgebraicGeometry.ProjTwistSections
open HomogeneousLocalization

universe u w

namespace AlgebraicGeometry.Scheme.Modules

/-- The pullback of a multiple of a section is the pullback of the scalar times the pullback of the
section. -/
theorem pullbackSection_smul {X Y : Scheme.{u}} (f : Y ⟶ X) (F : X.Modules)
    (U : X.Opens) (V : Y.Opens) (h : V ≤ f ⁻¹ᵁ U) (r : Γ(X, U)) (a : Γ(F, U)) :
    pullbackSection f F U V h (r • a) =
      (((Scheme.Modules.pullback f).obj F).smul (f.appLE U V h r)).asHom.hom
        (pullbackSection f F U V h a) := by
  have hps : ∀ b : Γ(F, U), pullbackSection f F U V h b =
      ((Scheme.Modules.pullback f).obj F).presheaf.map (homOfLE h).op
        (DCAG.AlgebraicGeometry.PullbackUnit.pullbackSectionOn f F U b) := fun _ ↦ rfl
  rw [hps, hps, DCAG.AlgebraicGeometry.PullbackUnit.pullbackSectionOn_smul, Scheme.Modules.map_smul,
    Scheme.Modules.smul_apply]
  rfl

/-- Restriction from `U` to `U'` followed by pullback to `V ≤ f⁻¹U'` is pullback from `U` to `V`. -/
theorem pullbackSection_res {X Y : Scheme.{u}} (f : Y ⟶ X) (F : X.Modules)
    {U U' : X.Opens} (hU : U' ≤ U) (V : Y.Opens) (h : V ≤ f ⁻¹ᵁ U') (a : Γ(F, U)) :
    pullbackSection f F U' V h (F.presheaf.map (homOfLE hU).op a) =
      pullbackSection f F U V (h.trans ((Opens.map f.base).map (homOfLE hU)).le) a := by
  have hnat : ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app F).val.app (op U')
        (F.presheaf.map (homOfLE hU).op a) =
      ((Scheme.Modules.pullback f).obj F).presheaf.map
        ((Opens.map f.base).map (homOfLE hU)).op
        (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app F).val.app (op U) a) :=
    PresheafOfModules.naturality_apply
      ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app F).val (homOfLE hU).op a
  have hmap : ((Scheme.Modules.pullback f).obj F).presheaf.map
          ((Opens.map f.base).map (homOfLE hU)).op ≫
        ((Scheme.Modules.pullback f).obj F).presheaf.map (homOfLE h).op =
      ((Scheme.Modules.pullback f).obj F).presheaf.map
        (homOfLE (h.trans ((Opens.map f.base).map (homOfLE hU)).le)).op := by
    rw [← Functor.map_comp,
      show ((Opens.map f.base).map (homOfLE hU)).op ≫ (homOfLE h).op =
        (homOfLE (h.trans ((Opens.map f.base).map (homOfLE hU)).le)).op from
          Subsingleton.elim _ _]
  change ((Scheme.Modules.pullback f).obj F).presheaf.map (homOfLE h).op
      (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app F).val.app (op U')
        (F.presheaf.map (homOfLE hU).op a)) = _
  rw [hnat]
  exact (ConcreteCategory.comp_apply
      (((Scheme.Modules.pullback f).obj F).presheaf.map
        ((Opens.map f.base).map (homOfLE hU)).op)
      (((Scheme.Modules.pullback f).obj F).presheaf.map (homOfLE h).op) _).symm.trans
    (congrArg
      (fun φ : ((Scheme.Modules.pullback f).obj F).presheaf.obj (op (f ⁻¹ᵁ U)) ⟶
          ((Scheme.Modules.pullback f).obj F).presheaf.obj (op V) ↦
        ConcreteCategory.hom φ
          (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app F).val.app (op U) a)) hmap)

end AlgebraicGeometry.Scheme.Modules

namespace DCAG.TwistPullbackRatio

variable {S : Type u} [CommRing S] {σ : Type w} [SetLike σ S] [AddSubgroupClass σ S]
  (𝒮 : ℕ → σ) [GradedRing 𝒮]

attribute [local implicit_reducible] TopCat.Sheaf sheafCompose
  DCAG.SheafOfModules.TensorSheafification.structureSheaf
attribute [local instance_reducible] ProjectiveSpectrum.top

/-- Let `p` and `q` have degree one and let `g` be a morphism to `Proj 𝒮` with image in `D₊(q)`. The
pullback of the section `p` of `𝒪(1)` is the image of `p / q` times the pullback of the section `q`.
-/
theorem pullbackSection_degreeSection_eq_smul {Y : Scheme.{u}} {p q : S} (hp : p ∈ 𝒮 1)
    (hq : q ∈ 𝒮 1) (g : Y ⟶ AlgebraicGeometry.Proj 𝒮)
    (hg : g ⁻¹ᵁ AlgebraicGeometry.Proj.basicOpen 𝒮 q = ⊤) :
    Scheme.Modules.pullbackSection g (O1 𝒮) (AlgebraicGeometry.Proj.basicOpen 𝒮 q) ⊤ hg.ge
        ((O1 𝒮).presheaf.map
          (homOfLE (le_top (a := AlgebraicGeometry.Proj.basicOpen 𝒮 q))).op
          (degreeSection 𝒮 1 ⟨p, hp⟩)) =
      (((Scheme.Modules.pullback g).obj (O1 𝒮)).smul
            ((DCAG.AlgebraicGeometry.ProjF1DegreeOneChart.chartHomEquiv 𝒮 hq Nat.one_pos Y
              ⟨g, hg⟩).hom (Away.mk 𝒮 hq 1 p (by simpa using hp)))).asHom.hom
        (Scheme.Modules.pullbackSection g (O1 𝒮) (AlgebraicGeometry.Proj.basicOpen 𝒮 q) ⊤ hg.ge
          ((O1 𝒮).presheaf.map
            (homOfLE (le_top (a := AlgebraicGeometry.Proj.basicOpen 𝒮 q))).op
            (degreeSection 𝒮 1 ⟨q, hq⟩))) := by
  have hscal := congrArg
    (fun φ : CommRingCat.of (HomogeneousLocalization.Away 𝒮 q) ⟶ Γ(Y, ⊤) ↦
      φ.hom (Away.mk 𝒮 hq 1 p (by simpa using hp)))
    (DCAG.AlgebraicGeometry.ProjAwayChartFactor.chartHomEquiv_apply 𝒮 hq Nat.one_pos hg)
  dsimp only at hscal
  rw [degreeSection_res_eq 𝒮 hp hq, Scheme.Modules.pullbackSection_smul]
  exact congrArg (fun r ↦ (((Scheme.Modules.pullback g).obj (O1 𝒮)).smul r).asHom.hom _) hscal.symm

end DCAG.TwistPullbackRatio

end
