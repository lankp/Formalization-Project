/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Descent/QuasiCoherent/MemberSitePresheaf.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.QuasiCoherent.DatumChartBaseChange
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.QuasiCoherent.FullnessViaSigmaSite
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.QuasiCoherent.MemberChartTestSpace
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.RelativeAmple
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.QuasiCompact
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleLocalRingFibreProduct
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiAffineTfaeComplete
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SeparatedCriteria
public import SchemeTheory.MorphismsOfSchemes.QuasiAffineSource.Basic
public import SchemeTheory.PropertiesOfSchemes.AmpleAndExtension.Separated
public import SchemeTheory.PropertiesOfSchemes.AmpleBridge.Basic

/-!
# The sections of a descent datum over the charts of étale morphisms

Let `D` be a descent datum of quasi-coherent modules `Fᵢ` for étale morphisms `fᵢ : Yᵢ ⟶ X`. The
site of the charts of the `fᵢ` has as objects the pairs of an index `i` and an étale chart `V` of
`Yᵢ`.

## Main definitions

* `AlgebraicGeometry.Space.QuasiCoherentDescent.memberTransitionChart`: the chart of `Yᵢ` given by
  a chart of `Yⱼ` and a morphism of charts of `X` to a chart of `Yᵢ`.
* `AlgebraicGeometry.Space.QuasiCoherentDescent.memberTransitionHom`: the morphism of charts of
  `Yᵢ` given by a morphism of charts of `X`.
* `AlgebraicGeometry.Space.QuasiCoherentDescent.memberDatumObj`: the module of sections of `Fᵢ`
  over `V`, for an object `(i, V)`.

## Main results

* `AlgebraicGeometry.Space.QuasiCoherentDescent.transitionEtaleForm_val_app_apply`: the value of a
  transition isomorphism on a section.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace AlgebraicGeometry.Space.QuasiCoherentDescent

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- A morphism of the étale restrictions of two modules along two different étale morphisms,
conjugated from a morphism of the inverse images, read on a section of the source restriction. -/
theorem etaleConjugate_val_app_apply {T C₁ C₂ : AlgebraicSpaces B S hS} (vi : T ⟶ C₁)
    (vj : T ⟶ C₂) (hvi : IsEtale B S hS vi.hom) (hvj : IsEtale B S hS vj.hom)
    (Mi : Modules.{u, u} B S hS C₁.1 C₁.2) (Mj : Modules.{u, u} B S hS C₂.1 C₂.2)
    (β : (modulePullback B S hS vi).obj Mi ⟶ (modulePullback B S hS vj).obj Mj)
    (θ : (etaleModulePullback.{u, u} B S hS vi hvi).obj Mi ⟶
      (etaleModulePullback.{u, u} B S hS vj hvj).obj Mj)
    (hθ : θ = (modulePullbackIsoEtaleModulePullback B S hS vi hvi).inv.app Mi ≫ β ≫
      (modulePullbackIsoEtaleModulePullback B S hS vj hvj).hom.app Mj)
    (U : SmallEtale B S hS T.1)
    (s : ((etaleModulePullback.{u, u} B S hS vi hvi).obj Mi).val.obj (.op U)) :
    θ.val.app (.op U) s =
      etaleSect B S hS vj hvj Mj U
        (β.val.app (.op U) (etaleSectInv B S hS vi hvi Mi U s)) := by
  subst hθ
  simp only [etaleSect, etaleSectInv, comp_val_app]

variable {I : Type v} {X : AlgebraicSpaces B S hS} (Yi : I → AlgebraicSpaces B S hS)
  (f : ∀ i, Yi i ⟶ X)

/-- On sections over étale charts, `transitionEtaleForm` is `transitionHom` read through
`etaleSectInv` and `etaleSect`. -/
theorem transitionEtaleForm_val_app_apply (D : DescentDatum B S hS Yi f)
    {T : AlgebraicSpaces B S hS} (i j : I) (v : T ⟶ pair B S hS Yi f i j) (vi : T ⟶ Yi i)
    (vj : T ⟶ Yi j) (hvi : IsEtale B S hS vi.hom) (hvj : IsEtale B S hS vj.hom)
    (hi : v ≫ pairFst B S hS Yi f i j = vi) (hj : v ≫ pairSnd B S hS Yi f i j = vj)
    (U : SmallEtale B S hS T.1)
    (s : ((etaleModulePullback.{u, u} B S hS vi hvi).obj (D.F i)).val.obj (.op U)) :
    (transitionEtaleForm B S hS Yi f D i j v vi vj hvi hvj hi hj).val.app (.op U) s =
      etaleSect B S hS vj hvj (D.F j) U
        ((transitionHom B S hS Yi f D i j v vi vj hi hj).val.app (.op U)
          (etaleSectInv B S hS vi hvi (D.F i) U s)) :=
  etaleConjugate_val_app_apply B S hS vi vj hvi hvj (D.F i) (D.F j)
    (transitionHom B S hS Yi f D i j v vi vj hi hj)
    (transitionEtaleForm B S hS Yi f D i j v vi vj hvi hvj hi hj) rfl U s

/-- A restriction map of an `𝒪`-module along a morphism of charts equal to an identity acts as the
identity on a section. -/
theorem val_map_eq_id_hom_apply {C₀ : AlgebraicSpaces B S hS}
    (M : Modules.{u, u} B S hS C₀.1 C₀.2)
    {Z : (smallEtaleRingedSite B S hS C₀.1 C₀.2).Cᵒᵖ} (c : Z ⟶ Z) (hc : c = 𝟙 Z)
    (m : M.val.obj Z) :
    ModuleCat.Hom.hom (M.val.map c) m = m := by
  subst hc
  exact CategoryTheory.congr_fun (M.val.map_id Z) m

variable (hf : ∀ i, IsEtale B S hS (f i).hom)

/-- The identity chart of the chart space of a chart: the chart space is represented by the scheme
of the chart, and this is the identity of that scheme read as a chart of it. -/
abbrev chartSpaceIdChart (Z : AlgebraicSpaces B S hS) (W : SmallEtale B S hS Z.1) :
    SmallEtale B S hS (chartSpace B S hS Z W).1 :=
  idEtaleChart B S hS ((SmallEtale.toOver B S hS Z.1).obj W)

/-- The chart of the target member that a morphism of the site of the charts of the members
induces: the identity chart of the chart space of the source chart, pushed forward along the
morphism to the target member. -/
abbrev memberTransitionChart {i j : I} (V : SmallEtale B S hS (Yi i).1)
    (V' : SmallEtale B S hS (Yi j).1)
    (k : (smallEtalePostcomp B S hS (f j) (hf j)).obj V' ⟶
      (smallEtalePostcomp B S hS (f i) (hf i)).obj V) :
    SmallEtale B S hS (Yi i).1 :=
  (smallEtalePostcomp B S hS (memberChartMap B S hS Yi f hf V V' k)
    (isEtale_memberChartMap B S hS Yi f hf V V' k)).obj (chartSpaceIdChart B S hS (Yi j) V')

/-- The morphism of charts of the target member that a morphism of the site of the charts of the
members induces. -/
def memberTransitionHom {i j : I} (V : SmallEtale B S hS (Yi i).1)
    (V' : SmallEtale B S hS (Yi j).1)
    (k : (smallEtalePostcomp B S hS (f j) (hf j)).obj V' ⟶
      (smallEtalePostcomp B S hS (f i) (hf i)).obj V) :
    memberTransitionChart B S hS Yi f hf V V' k ⟶ V :=
  ((SmallEtale.chartLocalization B S hS (Yi i).1 V).obj
    ((smallEtalePostcomp B S hS (chartMap B S hS X k) (isEtale_chartMap B S hS X k)).obj
      (chartSpaceIdChart B S hS (Yi j) V'))).hom

/-- The morphism of charts induced by a morphism of the site of the charts of the members has that
morphism as its underlying morphism of the big fppf site. -/
theorem memberTransitionHom_hom_left {i j : I} (V : SmallEtale B S hS (Yi i).1)
    (V' : SmallEtale B S hS (Yi j).1)
    (k : (smallEtalePostcomp B S hS (f j) (hf j)).obj V' ⟶
      (smallEtalePostcomp B S hS (f i) (hf i)).obj V) :
    (memberTransitionHom B S hS Yi f hf V V' k).hom.left = k.hom.left := rfl

/-- The structure morphism of a chart of a member is the morphism to the target member attached to
an identity morphism of the site of the charts of the members. -/
theorem chartToSpace_eq_memberChartMap {j : I} (V' : SmallEtale B S hS (Yi j).1)
    (k : (smallEtalePostcomp B S hS (f j) (hf j)).obj V' ⟶
      (smallEtalePostcomp B S hS (f j) (hf j)).obj V')
    (hk : k = 𝟙 ((smallEtalePostcomp B S hS (f j) (hf j)).obj V')) :
    chartToSpace B S hS (Yi j) V' = memberChartMap B S hS Yi f hf V' V' k := by
  subst hk
  rfl

/-- The second projection of the morphism to `Yᵢ ×_X Yⱼ` given by a morphism of charts is the
morphism given by the identity of the second chart. -/
theorem memberChartPair_snd_of_eq_id {i j : I} (V : SmallEtale B S hS (Yi i).1)
    (V' : SmallEtale B S hS (Yi j).1)
    (k : (smallEtalePostcomp B S hS (f j) (hf j)).obj V' ⟶
      (smallEtalePostcomp B S hS (f i) (hf i)).obj V)
    (k' : (smallEtalePostcomp B S hS (f j) (hf j)).obj V' ⟶
      (smallEtalePostcomp B S hS (f j) (hf j)).obj V')
    (hk' : k' = 𝟙 ((smallEtalePostcomp B S hS (f j) (hf j)).obj V')) :
    memberChartPair B S hS Yi f hf V V' k ≫ pairSnd B S hS Yi f i j =
      memberChartMap B S hS Yi f hf V' V' k' :=
  (memberChartPair_snd B S hS Yi f hf V V' k).trans
    (chartToSpace_eq_memberChartMap B S hS Yi f hf V' k' hk')

section CoverDense

variable [(memberFunctor B S hS Yi f hf).IsCoverDense (SmallEtale.topology B S hS X.1)]

/-- The sections of a descent datum over an object of the site of the charts of the members: the
sections of the component module of that member over the chart which the identity morphism of the
site induces, as a module over the structure ring of the induced chart of `X`. -/
abbrev memberDatumObj (D : DescentDatum B S hS Yi f) (p : (MemberSite B S hS Yi f hf)ᵒᵖ) :
    ModuleCat ((memberRing B S hS Yi f hf).obj.obj p) :=
  (D.F p.unop.1).val.obj (Opposite.op
    ((smallEtalePostcomp B S hS
        (memberChartMap B S hS Yi f hf p.unop.2 p.unop.2 (memberHom B S hS Yi f hf (𝟙 p).unop))
        (isEtale_memberChartMap B S hS Yi f hf p.unop.2 p.unop.2
          (memberHom B S hS Yi f hf (𝟙 p).unop))).obj
      (chartSpaceIdChart B S hS (Yi p.unop.1) p.unop.2)))

/-- The congruence of a function, with the equation as first argument. -/
theorem apply_congr {α β : Sort*} {a₁ a₂ : α} (h : a₁ = a₂) (F : α → β) : F a₁ = F a₂ :=
  congrArg F h

end CoverDense

end AlgebraicGeometry.Space.QuasiCoherentDescent

end
