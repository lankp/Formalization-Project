/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Descent/QuasiCoherent/MemberSiteOfPresheaf/
RestrictionMap.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.QuasiCoherent.MemberSiteOfPresheaf.Coercions
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.QuasiCoherent.MemberSiteOfPresheaf.CompositionLaw

/-!
# The restriction maps of a descent datum are additive and functorial

Let `D` be a descent datum of quasi-coherent modules `Fᵢ` for étale morphisms `fᵢ : Yᵢ ⟶ X`. The
site of the charts of the `fᵢ` has as objects the pairs of an index `i` and an étale chart `V` of
`Yᵢ`.

## Main results

* `AlgebraicGeometry.Space.QuasiCoherentDescent.isAdditiveMap_memberDatumAbMap`: the restriction
  maps are additive.
* `AlgebraicGeometry.Space.QuasiCoherentDescent.toAddMonoidHom_memberDatumAbMap_id_apply`: the
  restriction map of an identity is the identity.
* `AlgebraicGeometry.Space.QuasiCoherentDescent.toAddMonoidHom_memberDatumAbMap_comp_apply`: the
  restriction maps compose.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace AlgebraicGeometry.Space.QuasiCoherentDescent

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
variable {I : Type v} {X : AlgebraicSpaces B S hS} (Yi : I → AlgebraicSpaces B S hS)
  (f : ∀ i, Yi i ⟶ X) (hf : ∀ i, IsEtale B S hS (f i).hom)

section CoverDense

variable [(memberFunctor B S hS Yi f hf).IsCoverDense (SmallEtale.topology B S hS X.1)]

/-- The restriction map of a descent datum along a morphism of the site of the charts is additive:
it is a restriction map of a module followed by a transition isomorphism. -/
theorem isAdditiveMap_memberDatumAbMap (D : DescentDatum B S hS Yi f) (p q :
    (MemberSite B S hS Yi f hf)ᵒᵖ)
      (g : p ⟶ q) :
      IsAdditiveMap (M := ↥(memberDatumObj B S hS Yi f hf D p)) (N := ↥(memberDatumObj B S hS
        Yi f hf D q)) (fun m ↦ (transitionEtaleForm B S hS Yi f D p.unop.1 q.unop.1
        (memberChartPair B S hS Yi f hf p.unop.2 q.unop.2 (memberHom B S hS Yi f hf g.unop))
        (memberChartMap B S hS Yi f hf p.unop.2 q.unop.2 (memberHom B S hS Yi f hf g.unop))
        (memberChartMap B S hS Yi f hf q.unop.2 q.unop.2 (memberHom B S hS Yi f hf (𝟙 q).unop))
        (isEtale_memberChartMap B S hS Yi f hf p.unop.2 q.unop.2 (memberHom B S hS Yi f hf g.unop))
        (isEtale_memberChartMap B S hS Yi f hf q.unop.2 q.unop.2 (memberHom B S hS Yi f hf (𝟙
        q).unop)) (memberChartPair_fst B S hS Yi f hf p.unop.2 q.unop.2 (memberHom B S hS Yi f hf
        g.unop)) (memberChartPair_snd_of_eq_id B S hS Yi f hf p.unop.2 q.unop.2 (memberHom B S hS Yi
        f hf
        g.unop) (memberHom B S hS Yi f hf (𝟙 q).unop) rfl)).val.app (Opposite.op (chartSpaceIdChart
        B S hS (Yi q.unop.1) q.unop.2)) (ModuleCat.Hom.hom ((D.F p.unop.1).val.map (Quiver.Hom.op (X
        := (((smallEtalePostcomp B S hS (memberChartMap B S hS Yi f hf p.unop.2 q.unop.2 (memberHom
        B S hS Yi f hf g.unop)) (isEtale_memberChartMap B S hS Yi f hf p.unop.2 q.unop.2 (memberHom
        B S hS Yi f hf g.unop))).obj (chartSpaceIdChart B S hS (Yi q.unop.1) q.unop.2)))) (Y :=
        (((smallEtalePostcomp B S hS (memberChartMap B S hS Yi f hf p.unop.2 p.unop.2 (memberHom B S
        hS Yi f hf (𝟙 p).unop)) (isEtale_memberChartMap B S hS Yi f hf p.unop.2 p.unop.2 (memberHom
        B S hS Yi f hf (𝟙 p).unop))).obj (chartSpaceIdChart B S hS (Yi p.unop.1) p.unop.2))))
        (memberTransitionHom B S hS Yi f hf p.unop.2 q.unop.2 (memberHom B S hS Yi f hf g.unop))))
        m)) :=
  ⟨val_app_apply_zero _ _ (moduleCat_hom_apply_zero _),
      fun x y ↦ val_app_apply_add _ _ _ _ (moduleCat_hom_apply_add _ x y)⟩

/-- A morphism of modules that is an identity fixes each section. -/
theorem val_app_apply_of_eq_id (C₀ : AlgebraicSpaces B S hS)
    {M : Modules.{u, u} B S hS C₀.1 C₀.2} (A : M ⟶ M) (hA : A = 𝟙 M)
    {Z : (smallEtaleRingedSite B S hS C₀.1 C₀.2).Cᵒᵖ} (z : M.val.obj Z) :
    A.val.app Z z = z := by
  subst hA
  rfl

/-- The restriction map of a descent datum along an identity is the identity. -/
theorem toAddMonoidHom_memberDatumAbMap_id_apply (D : DescentDatum B S hS Yi f)
      (p : (MemberSite B S hS Yi f hf)ᵒᵖ) (m : ↥(memberDatumObj B S hS Yi f hf D p)) :
      (IsAdditiveMap.toAddMonoidHom
        (isAdditiveMap_memberDatumAbMap B S hS Yi f hf D p p (𝟙 p))).toZeroHom.toFun m = m := by
  refine Eq.trans (IsAdditiveMap.toAddMonoidHom_apply _ m) ?_
  refine Eq.trans (val_app_apply_of_eq_id B S hS
    (chartSpace B S hS (Yi p.unop.1) p.unop.2) _ ?_ _) ?_
  · exact transitionEtaleForm_id B S hS Yi f D p.unop.1 _ _ _ _ _
  · exact val_map_eq_id_hom_apply B S hS (D.F p.unop.1) _ rfl m

/-- The value of the restriction map of a descent datum on a section, for equal sections `z` and
`w`. -/
theorem toAddMonoidHom_memberDatumAbMap_apply_of_eq (D : DescentDatum B S hS Yi f) (p q :
    (MemberSite B S hS
      Yi f hf)ᵒᵖ) (g : p ⟶ q) (z w : memberDatumObj B S hS Yi f hf D p) (hzw : z = w) :
      (IsAdditiveMap.toAddMonoidHom (isAdditiveMap_memberDatumAbMap B S hS Yi f hf D p q
      g)).toZeroHom.toFun z = ((transitionEtaleForm B S hS Yi f D p.unop.1 q.unop.1
      (memberChartPair B S hS Yi f hf p.unop.2 q.unop.2 (memberHom B S hS Yi f hf g.unop))
      (memberChartMap B S hS Yi f hf p.unop.2 q.unop.2 (memberHom B S hS Yi f hf g.unop))
      (memberChartMap B S hS Yi f hf q.unop.2 q.unop.2 (memberHom B S hS Yi f hf (𝟙 q).unop))
      (isEtale_memberChartMap B S hS Yi f hf p.unop.2 q.unop.2 (memberHom B S hS Yi f hf g.unop))
      (isEtale_memberChartMap B S hS Yi f hf q.unop.2 q.unop.2 (memberHom B S hS Yi f hf (𝟙
      q).unop)) (memberChartPair_fst B S hS Yi f hf p.unop.2 q.unop.2 (memberHom B S hS Yi f hf
      g.unop)) (memberChartPair_snd_of_eq_id B S hS Yi f hf p.unop.2 q.unop.2 (memberHom B S hS Yi f
      hf
      g.unop) (memberHom B S hS Yi f hf (𝟙 q).unop) rfl)).val.app (Opposite.op (chartSpaceIdChart
      B S hS (Yi q.unop.1) q.unop.2)) (ModuleCat.Hom.hom ((D.F p.unop.1).val.map (Quiver.Hom.op (X
      := (((smallEtalePostcomp B S hS (memberChartMap B S hS Yi f hf p.unop.2 q.unop.2 (memberHom
      B S hS Yi f hf g.unop)) (isEtale_memberChartMap B S hS Yi f hf p.unop.2 q.unop.2 (memberHom
      B S hS Yi f hf g.unop))).obj (chartSpaceIdChart B S hS (Yi q.unop.1) q.unop.2)))) (Y :=
      (((smallEtalePostcomp B S hS (memberChartMap B S hS Yi f hf p.unop.2 p.unop.2 (memberHom B S
      hS Yi f hf (𝟙 p).unop)) (isEtale_memberChartMap B S hS Yi f hf p.unop.2 p.unop.2 (memberHom
      B S hS Yi f hf (𝟙 p).unop))).obj (chartSpaceIdChart B S hS (Yi p.unop.1) p.unop.2))))
      (memberTransitionHom B S hS Yi f hf p.unop.2 q.unop.2 (memberHom B S hS Yi f hf g.unop))))
      w)) := by
  subst hzw
  exact IsAdditiveMap.toAddMonoidHom_apply _ _

/-- The value of the restriction map of a descent datum on a section. -/
theorem toAddMonoidHom_memberDatumAbMap_apply (D : DescentDatum B S hS Yi f) (p q :
    (MemberSite B S hS Yi f
      hf)ᵒᵖ) (g : p ⟶ q) (m : memberDatumObj B S hS Yi f hf D p) :
      (IsAdditiveMap.toAddMonoidHom (isAdditiveMap_memberDatumAbMap B S hS Yi f hf D p q
      g)).toZeroHom.toFun m = ((transitionEtaleForm B S hS Yi f D p.unop.1 q.unop.1
      (memberChartPair B S hS Yi f hf p.unop.2 q.unop.2 (memberHom B S hS Yi f hf g.unop))
      (memberChartMap B S hS Yi f hf p.unop.2 q.unop.2 (memberHom B S hS Yi f hf g.unop))
      (memberChartMap B S hS Yi f hf q.unop.2 q.unop.2 (memberHom B S hS Yi f hf (𝟙 q).unop))
      (isEtale_memberChartMap B S hS Yi f hf p.unop.2 q.unop.2 (memberHom B S hS Yi f hf g.unop))
      (isEtale_memberChartMap B S hS Yi f hf q.unop.2 q.unop.2 (memberHom B S hS Yi f hf (𝟙
      q).unop)) (memberChartPair_fst B S hS Yi f hf p.unop.2 q.unop.2 (memberHom B S hS Yi f hf
      g.unop)) (memberChartPair_snd_of_eq_id B S hS Yi f hf p.unop.2 q.unop.2 (memberHom B S hS Yi f
      hf
      g.unop) (memberHom B S hS Yi f hf (𝟙 q).unop) rfl)).val.app (Opposite.op (chartSpaceIdChart
      B S hS (Yi q.unop.1) q.unop.2)) (ModuleCat.Hom.hom ((D.F p.unop.1).val.map (Quiver.Hom.op (X
      := (((smallEtalePostcomp B S hS (memberChartMap B S hS Yi f hf p.unop.2 q.unop.2 (memberHom
      B S hS Yi f hf g.unop)) (isEtale_memberChartMap B S hS Yi f hf p.unop.2 q.unop.2 (memberHom
      B S hS Yi f hf g.unop))).obj (chartSpaceIdChart B S hS (Yi q.unop.1) q.unop.2)))) (Y :=
      (((smallEtalePostcomp B S hS (memberChartMap B S hS Yi f hf p.unop.2 p.unop.2 (memberHom B S
      hS Yi f hf (𝟙 p).unop)) (isEtale_memberChartMap B S hS Yi f hf p.unop.2 p.unop.2 (memberHom
      B S hS Yi f hf (𝟙 p).unop))).obj (chartSpaceIdChart B S hS (Yi p.unop.1) p.unop.2))))
      (memberTransitionHom B S hS Yi f hf p.unop.2 q.unop.2 (memberHom B S hS Yi f hf g.unop))))
      m)) :=
  toAddMonoidHom_memberDatumAbMap_apply_of_eq B S hS Yi f hf D p q g m m rfl

/-- The value of the composition of two restriction maps of a descent datum on a section. -/
theorem toAddMonoidHom_memberDatumAbMap_comp_apply_eq_transitionEtaleForm (D : DescentDatum B S hS
    Yi f) (p q r : (MemberSite B
      S hS Yi f hf)ᵒᵖ) (g : p ⟶ q) (h : q ⟶ r) (m : memberDatumObj B S hS Yi f hf D p) :
      (IsAdditiveMap.toAddMonoidHom (isAdditiveMap_memberDatumAbMap B S hS Yi f hf D q r
      h)).toZeroHom.toFun ((IsAdditiveMap.toAddMonoidHom (isAdditiveMap_memberDatumAbMap B S hS Yi f
      hf
      D p q g)).toZeroHom.toFun m) = ((transitionEtaleForm B S hS Yi f D q.unop.1 r.unop.1
      (memberChartPair B S hS Yi f hf q.unop.2 r.unop.2 (memberHom B S hS Yi f hf h.unop))
      (memberChartMap B S hS Yi f hf q.unop.2 r.unop.2 (memberHom B S hS Yi f hf h.unop))
      (memberChartMap B S hS Yi f hf r.unop.2 r.unop.2 (memberHom B S hS Yi f hf (𝟙 r).unop))
      (isEtale_memberChartMap B S hS Yi f hf q.unop.2 r.unop.2 (memberHom B S hS Yi f hf h.unop))
      (isEtale_memberChartMap B S hS Yi f hf r.unop.2 r.unop.2 (memberHom B S hS Yi f hf (𝟙
      r).unop)) (memberChartPair_fst B S hS Yi f hf q.unop.2 r.unop.2 (memberHom B S hS Yi f hf
      h.unop)) (memberChartPair_snd_of_eq_id B S hS Yi f hf q.unop.2 r.unop.2 (memberHom B S hS Yi f
      hf
      h.unop) (memberHom B S hS Yi f hf (𝟙 r).unop) rfl)).val.app (Opposite.op (chartSpaceIdChart
      B S hS (Yi r.unop.1) r.unop.2)) (ModuleCat.Hom.hom ((D.F q.unop.1).val.map (Quiver.Hom.op (X
      := (((smallEtalePostcomp B S hS (memberChartMap B S hS Yi f hf q.unop.2 r.unop.2 (memberHom
      B S hS Yi f hf h.unop)) (isEtale_memberChartMap B S hS Yi f hf q.unop.2 r.unop.2 (memberHom
      B S hS Yi f hf h.unop))).obj (chartSpaceIdChart B S hS (Yi r.unop.1) r.unop.2)))) (Y :=
      (((smallEtalePostcomp B S hS (memberChartMap B S hS Yi f hf q.unop.2 q.unop.2 (memberHom B S
      hS Yi f hf (𝟙 q).unop)) (isEtale_memberChartMap B S hS Yi f hf q.unop.2 q.unop.2 (memberHom
      B S hS Yi f hf (𝟙 q).unop))).obj (chartSpaceIdChart B S hS (Yi q.unop.1) q.unop.2))))
      (memberTransitionHom B S hS Yi f hf q.unop.2 r.unop.2 (memberHom B S hS Yi f hf h.unop))))
      ((transitionEtaleForm B S hS Yi f D p.unop.1 q.unop.1 (memberChartPair B S hS Yi f hf
      p.unop.2 q.unop.2 (memberHom B S hS Yi f hf g.unop)) (memberChartMap B S hS Yi f hf p.unop.2
      q.unop.2 (memberHom B S hS Yi f hf g.unop)) (memberChartMap B S hS Yi f hf q.unop.2 q.unop.2
      (memberHom B S hS Yi f hf (𝟙 q).unop)) (isEtale_memberChartMap B S hS Yi f hf p.unop.2
      q.unop.2 (memberHom B S hS Yi f hf g.unop)) (isEtale_memberChartMap B S hS Yi f hf q.unop.2
      q.unop.2 (memberHom B S hS Yi f hf (𝟙 q).unop)) (memberChartPair_fst B S hS Yi f hf p.unop.2
      q.unop.2 (memberHom B S hS Yi f hf g.unop)) (memberChartPair_snd_of_eq_id B S hS Yi f hf
      p.unop.2
      q.unop.2 (memberHom B S hS Yi f hf g.unop) (memberHom B S hS Yi f hf (𝟙 q).unop)
      rfl)).val.app (Opposite.op (chartSpaceIdChart B S hS (Yi q.unop.1) q.unop.2))
      (ModuleCat.Hom.hom ((D.F p.unop.1).val.map (Quiver.Hom.op (X := (((smallEtalePostcomp B S hS
      (memberChartMap B S hS Yi f hf p.unop.2 q.unop.2 (memberHom B S hS Yi f hf g.unop))
      (isEtale_memberChartMap B S hS Yi f hf p.unop.2 q.unop.2 (memberHom B S hS Yi f hf
      g.unop))).obj (chartSpaceIdChart B S hS (Yi q.unop.1) q.unop.2)))) (Y :=
      (((smallEtalePostcomp B S hS (memberChartMap B S hS Yi f hf p.unop.2 p.unop.2 (memberHom B S
      hS Yi f hf (𝟙 p).unop)) (isEtale_memberChartMap B S hS Yi f hf p.unop.2 p.unop.2 (memberHom
      B S hS Yi f hf (𝟙 p).unop))).obj (chartSpaceIdChart B S hS (Yi p.unop.1) p.unop.2))))
      (memberTransitionHom B S hS Yi f hf p.unop.2 q.unop.2 (memberHom B S hS Yi f hf g.unop))))
      m)))) :=
  toAddMonoidHom_memberDatumAbMap_apply_of_eq B S hS Yi f hf D q r h _ _
    (toAddMonoidHom_memberDatumAbMap_apply B S hS Yi f hf D p q g m)

/-- The restriction of a section along a composition of morphisms of the site is the iterated
restriction. -/
theorem memberDatumRestrict_comp_apply_of_eq (D : DescentDatum B S hS Yi f) (p q r : (MemberSite B
      S hS Yi f hf)ᵒᵖ) (g : p ⟶ q) (h : q ⟶ r) (gh : p ⟶ r) (hgh : gh = g ≫ h) (cc :
      ((smallEtalePostcomp B S hS (memberChartMap B S hS Yi f hf p.unop.2 r.unop.2 (memberHom B S
      hS Yi f hf gh.unop)) (isEtale_memberChartMap B S hS Yi f hf p.unop.2 r.unop.2 (memberHom B S
      hS Yi f hf gh.unop))).obj (chartSpaceIdChart B S hS (Yi r.unop.1) r.unop.2)) ⟶
      ((smallEtalePostcomp B S hS (memberChartMap B S hS Yi f hf p.unop.2 q.unop.2 (memberHom B S
      hS Yi f hf g.unop)) (isEtale_memberChartMap B S hS Yi f hf p.unop.2 q.unop.2 (memberHom B S
      hS Yi f hf g.unop))).obj (chartSpaceIdChart B S hS (Yi q.unop.1) q.unop.2))) (hcc : HEq cc
      ((smallEtalePostcomp B S hS (memberChartMap B S hS Yi f hf p.unop.2 q.unop.2 (memberHom B S
      hS Yi f hf g.unop)) (isEtale_memberChartMap B S hS Yi f hf p.unop.2 q.unop.2 (memberHom B S
      hS Yi f hf g.unop))).map (memberChartSpaceHom B S hS Yi f hf q.unop.2 r.unop.2 (memberHom B
      S hS Yi f hf h.unop)))) (m : memberDatumObj B S hS Yi f hf D p) : (ModuleCat.Hom.hom ((D.F
      p.unop.1).val.map (Quiver.Hom.op (X := ((smallEtalePostcomp B S hS (memberChartMap B S hS Yi
      f hf p.unop.2 r.unop.2 (memberHom B S hS Yi f hf gh.unop)) (isEtale_memberChartMap B S hS Yi
      f hf p.unop.2 r.unop.2 (memberHom B S hS Yi f hf gh.unop))).obj (chartSpaceIdChart B S hS
      (Yi r.unop.1) r.unop.2))) (Y := ((smallEtalePostcomp B S hS (memberChartMap B S hS Yi f hf
      p.unop.2 p.unop.2 (memberHom B S hS Yi f hf (𝟙 p).unop)) (isEtale_memberChartMap B S hS Yi f
      hf p.unop.2 p.unop.2 (memberHom B S hS Yi f hf (𝟙 p).unop))).obj (chartSpaceIdChart B S hS
      (Yi p.unop.1) p.unop.2))) (memberTransitionHom B S hS Yi f hf p.unop.2 r.unop.2 (memberHom B
      S hS Yi f hf gh.unop))))) m = (D.F p.unop.1).val.map cc.op ((ModuleCat.Hom.hom ((D.F
      p.unop.1).val.map (Quiver.Hom.op (X := ((smallEtalePostcomp B S hS (memberChartMap B S hS Yi
      f hf p.unop.2 q.unop.2 (memberHom B S hS Yi f hf g.unop)) (isEtale_memberChartMap B S hS Yi
      f hf p.unop.2 q.unop.2 (memberHom B S hS Yi f hf g.unop))).obj (chartSpaceIdChart B S hS (Yi
      q.unop.1) q.unop.2))) (Y := ((smallEtalePostcomp B S hS (memberChartMap B S hS Yi f hf
      p.unop.2 p.unop.2 (memberHom B S hS Yi f hf (𝟙 p).unop)) (isEtale_memberChartMap B S hS Yi f
      hf p.unop.2 p.unop.2 (memberHom B S hS Yi f hf (𝟙 p).unop))).obj (chartSpaceIdChart B S hS
      (Yi p.unop.1) p.unop.2))) (memberTransitionHom B S hS Yi f hf p.unop.2 q.unop.2 (memberHom B
      S hS Yi f hf g.unop))))) m) := by
  subst hgh
  obtain rfl := eq_of_heq hcc
  exact (val_map_comp_hom_apply B S hS (D.F p.unop.1) (Quiver.Hom.op (X := ((smallEtalePostcomp B S
    hS (memberChartMap B S hS Yi f hf p.unop.2 q.unop.2 (memberHom B S hS Yi f hf g.unop))
    (isEtale_memberChartMap B S hS Yi f hf p.unop.2 q.unop.2 (memberHom B S hS Yi f hf
    g.unop))).obj (chartSpaceIdChart B S hS (Yi q.unop.1) q.unop.2))) (Y := ((smallEtalePostcomp B
    S hS (memberChartMap B S hS Yi f hf p.unop.2 p.unop.2 (memberHom B S hS Yi f hf (𝟙 p).unop))
    (isEtale_memberChartMap B S hS Yi f hf p.unop.2 p.unop.2 (memberHom B S hS Yi f hf (𝟙
    p).unop))).obj (chartSpaceIdChart B S hS (Yi p.unop.1) p.unop.2))) (memberTransitionHom B S hS
    Yi f hf p.unop.2 q.unop.2 (memberHom B S hS Yi f hf g.unop))) ((smallEtalePostcomp B S hS
    (memberChartMap B S hS Yi f hf p.unop.2 q.unop.2 (memberHom B S hS Yi f hf g.unop))
    (isEtale_memberChartMap B S hS Yi f hf p.unop.2 q.unop.2 (memberHom B S hS Yi f hf
    g.unop))).map (memberChartSpaceHom B S hS Yi f hf q.unop.2 r.unop.2 (memberHom B S hS Yi f hf
    h.unop))).op m).symm

/-- The transition isomorphisms of a descent datum along two morphisms of the site compose to that
along the composition `gh`. -/
theorem memberDatumAb_comp_apply_of_eq (D : DescentDatum B S hS Yi f) (p q r : (MemberSite B S hS
      Yi f hf)ᵒᵖ) (g : p ⟶ q) (h : q ⟶ r) (gh : p ⟶ r) (hgh : gh = g ≫ h) (cc :
      ((smallEtalePostcomp B S hS (memberChartMap B S hS Yi f hf p.unop.2 r.unop.2 (memberHom B S
      hS Yi f hf gh.unop)) (isEtale_memberChartMap B S hS Yi f hf p.unop.2 r.unop.2 (memberHom B S
      hS Yi f hf gh.unop))).obj (chartSpaceIdChart B S hS (Yi r.unop.1) r.unop.2)) ⟶
      ((smallEtalePostcomp B S hS (memberChartMap B S hS Yi f hf p.unop.2 q.unop.2 (memberHom B S
      hS Yi f hf g.unop)) (isEtale_memberChartMap B S hS Yi f hf p.unop.2 q.unop.2 (memberHom B S
      hS Yi f hf g.unop))).obj (chartSpaceIdChart B S hS (Yi q.unop.1) q.unop.2))) (hcc : HEq cc
      ((smallEtalePostcomp B S hS (memberChartMap B S hS Yi f hf p.unop.2 q.unop.2 (memberHom B S
      hS Yi f hf g.unop)) (isEtale_memberChartMap B S hS Yi f hf p.unop.2 q.unop.2 (memberHom B S
      hS Yi f hf g.unop))).map (memberChartSpaceHom B S hS Yi f hf q.unop.2 r.unop.2 (memberHom B
      S hS Yi f hf h.unop)))) (m : memberDatumObj B S hS Yi f hf D p) : @Eq ↥(memberDatumObj B
      S hS Yi f hf D r) ((transitionEtaleForm B S hS Yi f D q.unop.1 r.unop.1 (memberChartPair B S
      hS Yi f hf q.unop.2 r.unop.2 (memberHom B S hS Yi f hf h.unop)) (memberChartMap B S hS Yi f
      hf q.unop.2 r.unop.2 (memberHom B S hS Yi f hf h.unop)) (memberChartMap B S hS Yi f hf
      r.unop.2 r.unop.2 (memberHom B S hS Yi f hf (𝟙 r).unop)) (isEtale_memberChartMap B S hS Yi f
      hf q.unop.2 r.unop.2 (memberHom B S hS Yi f hf h.unop)) (isEtale_memberChartMap B S hS Yi f
      hf r.unop.2 r.unop.2 (memberHom B S hS Yi f hf (𝟙 r).unop)) (memberChartPair_fst B S hS Yi f
      hf q.unop.2 r.unop.2 (memberHom B S hS Yi f hf h.unop)) (memberChartPair_snd_of_eq_id B S hS
      Yi f hf
      q.unop.2 r.unop.2 (memberHom B S hS Yi f hf h.unop) (memberHom B S hS Yi f hf (𝟙 r).unop)
      rfl)).val.app (Opposite.op (chartSpaceIdChart B S hS (Yi r.unop.1) r.unop.2))
      (ModuleCat.Hom.hom ((D.F q.unop.1).val.map (Quiver.Hom.op (X := (((smallEtalePostcomp B S hS
      (memberChartMap B S hS Yi f hf q.unop.2 r.unop.2 (memberHom B S hS Yi f hf h.unop))
      (isEtale_memberChartMap B S hS Yi f hf q.unop.2 r.unop.2 (memberHom B S hS Yi f hf
      h.unop))).obj (chartSpaceIdChart B S hS (Yi r.unop.1) r.unop.2)))) (Y :=
      (((smallEtalePostcomp B S hS (memberChartMap B S hS Yi f hf q.unop.2 q.unop.2 (memberHom B S
      hS Yi f hf (𝟙 q).unop)) (isEtale_memberChartMap B S hS Yi f hf q.unop.2 q.unop.2 (memberHom
      B S hS Yi f hf (𝟙 q).unop))).obj (chartSpaceIdChart B S hS (Yi q.unop.1) q.unop.2))))
      (memberTransitionHom B S hS Yi f hf q.unop.2 r.unop.2 (memberHom B S hS Yi f hf h.unop))))
      ((transitionEtaleForm B S hS Yi f D p.unop.1 q.unop.1 (memberChartPair B S hS Yi f hf
      p.unop.2 q.unop.2 (memberHom B S hS Yi f hf g.unop)) (memberChartMap B S hS Yi f hf p.unop.2
      q.unop.2 (memberHom B S hS Yi f hf g.unop)) (memberChartMap B S hS Yi f hf q.unop.2 q.unop.2
      (memberHom B S hS Yi f hf (𝟙 q).unop)) (isEtale_memberChartMap B S hS Yi f hf p.unop.2
      q.unop.2 (memberHom B S hS Yi f hf g.unop)) (isEtale_memberChartMap B S hS Yi f hf q.unop.2
      q.unop.2 (memberHom B S hS Yi f hf (𝟙 q).unop)) (memberChartPair_fst B S hS Yi f hf p.unop.2
      q.unop.2 (memberHom B S hS Yi f hf g.unop)) (memberChartPair_snd_of_eq_id B S hS Yi f hf
      p.unop.2
      q.unop.2 (memberHom B S hS Yi f hf g.unop) (memberHom B S hS Yi f hf (𝟙 q).unop)
      rfl)).val.app (Opposite.op (chartSpaceIdChart B S hS (Yi q.unop.1) q.unop.2))
      (ModuleCat.Hom.hom ((D.F p.unop.1).val.map (Quiver.Hom.op (X := (((smallEtalePostcomp B S hS
      (memberChartMap B S hS Yi f hf p.unop.2 q.unop.2 (memberHom B S hS Yi f hf g.unop))
      (isEtale_memberChartMap B S hS Yi f hf p.unop.2 q.unop.2 (memberHom B S hS Yi f hf
      g.unop))).obj (chartSpaceIdChart B S hS (Yi q.unop.1) q.unop.2)))) (Y :=
      (((smallEtalePostcomp B S hS (memberChartMap B S hS Yi f hf p.unop.2 p.unop.2 (memberHom B S
      hS Yi f hf (𝟙 p).unop)) (isEtale_memberChartMap B S hS Yi f hf p.unop.2 p.unop.2 (memberHom
      B S hS Yi f hf (𝟙 p).unop))).obj (chartSpaceIdChart B S hS (Yi p.unop.1) p.unop.2))))
      (memberTransitionHom B S hS Yi f hf p.unop.2 q.unop.2 (memberHom B S hS Yi f hf g.unop))))
      m)))) ((transitionEtaleForm B S hS Yi f D p.unop.1 r.unop.1 (memberChartPair B S hS Yi f hf
      p.unop.2 r.unop.2 (memberHom B S hS Yi f hf gh.unop)) (memberChartMap B S hS Yi f hf
      p.unop.2 r.unop.2 (memberHom B S hS Yi f hf gh.unop)) (memberChartMap B S hS Yi f hf
      r.unop.2 r.unop.2 (memberHom B S hS Yi f hf (𝟙 r).unop)) (isEtale_memberChartMap B S hS Yi f
      hf p.unop.2 r.unop.2 (memberHom B S hS Yi f hf gh.unop)) (isEtale_memberChartMap B S hS Yi f
      hf r.unop.2 r.unop.2 (memberHom B S hS Yi f hf (𝟙 r).unop)) (memberChartPair_fst B S hS Yi f
      hf p.unop.2 r.unop.2 (memberHom B S hS Yi f hf gh.unop)) (memberChartPair_snd_of_eq_id B S hS
      Yi f
      hf p.unop.2 r.unop.2 (memberHom B S hS Yi f hf gh.unop) (memberHom B S hS Yi f hf (𝟙
      r).unop) rfl)).val.app (Opposite.op (chartSpaceIdChart B S hS (Yi r.unop.1) r.unop.2))
      (ModuleCat.Hom.hom ((D.F p.unop.1).val.map (Quiver.Hom.op (X := (((smallEtalePostcomp B S hS
      (memberChartMap B S hS Yi f hf p.unop.2 r.unop.2 (memberHom B S hS Yi f hf gh.unop))
      (isEtale_memberChartMap B S hS Yi f hf p.unop.2 r.unop.2 (memberHom B S hS Yi f hf
      gh.unop))).obj (chartSpaceIdChart B S hS (Yi r.unop.1) r.unop.2)))) (Y :=
      (((smallEtalePostcomp B S hS (memberChartMap B S hS Yi f hf p.unop.2 p.unop.2 (memberHom B S
      hS Yi f hf (𝟙 p).unop)) (isEtale_memberChartMap B S hS Yi f hf p.unop.2 p.unop.2 (memberHom
      B S hS Yi f hf (𝟙 p).unop))).obj (chartSpaceIdChart B S hS (Yi p.unop.1) p.unop.2))))
      (memberTransitionHom B S hS Yi f hf p.unop.2 r.unop.2 (memberHom B S hS Yi f hf gh.unop))))
      m)) := by
  have hba : memberHom B S hS Yi f hf gh.unop =
      memberHom B S hS Yi f hf h.unop ≫ memberHom B S hS Yi f hf g.unop := by
    subst hgh
    rfl
  exact memberTransitionEtaleForm_comp B S hS Yi f hf (i := p.unop.1) (j := q.unop.1) (k :=
    r.unop.1) D p.unop.2 q.unop.2 r.unop.2 (memberHom B S hS Yi f hf g.unop) (memberHom B S hS Yi
    f hf h.unop) (memberHom B S hS Yi f hf (𝟙 q).unop) rfl (memberHom B S hS Yi f hf (𝟙 r).unop)
    rfl (memberHom B S hS Yi f hf gh.unop) hba cc hcc (memberTransitionHom B S hS Yi f hf q.unop.2
    r.unop.2 (memberHom B S hS Yi f hf h.unop)) (heq_memberTransitionHom_postcomp B S hS Yi f hf q
    r h) ((smallEtalePostcomp B S hS (memberChartMap B S hS Yi f hf p.unop.2 p.unop.2 (memberHom B
    S hS Yi f hf (𝟙 p).unop)) (isEtale_memberChartMap B S hS Yi f hf p.unop.2 p.unop.2 (memberHom
    B S hS Yi f hf (𝟙 p).unop))).obj (chartSpaceIdChart B S hS (Yi p.unop.1) p.unop.2))
    (memberTransitionHom B S hS Yi f hf p.unop.2 q.unop.2 (memberHom B S hS Yi f hf g.unop))
    (memberTransitionHom B S hS Yi f hf p.unop.2 r.unop.2 (memberHom B S hS Yi f hf gh.unop)) m
    (memberDatumRestrict_comp_apply_of_eq B S hS Yi f hf D p q r g h gh hgh cc hcc m)

/-- The restriction maps of a descent datum along two morphisms of the site compose to that along
the composition `gh`. -/
theorem toAddMonoidHom_memberDatumAbMap_comp_apply_of_eq (D : DescentDatum B S hS Yi f) (p q r :
    (MemberSite
      B S hS Yi f hf)ᵒᵖ) (g : p ⟶ q) (h : q ⟶ r) (gh : p ⟶ r) (hgh : gh = g ≫ h) (cc :
      ((smallEtalePostcomp B S hS (memberChartMap B S hS Yi f hf p.unop.2 r.unop.2 (memberHom B S
      hS Yi f hf gh.unop)) (isEtale_memberChartMap B S hS Yi f hf p.unop.2 r.unop.2 (memberHom B S
      hS Yi f hf gh.unop))).obj (chartSpaceIdChart B S hS (Yi r.unop.1) r.unop.2)) ⟶
      ((smallEtalePostcomp B S hS (memberChartMap B S hS Yi f hf p.unop.2 q.unop.2 (memberHom B S
      hS Yi f hf g.unop)) (isEtale_memberChartMap B S hS Yi f hf p.unop.2 q.unop.2 (memberHom B S
      hS Yi f hf g.unop))).obj (chartSpaceIdChart B S hS (Yi q.unop.1) q.unop.2))) (hcc : HEq cc
      ((smallEtalePostcomp B S hS (memberChartMap B S hS Yi f hf p.unop.2 q.unop.2 (memberHom B S
      hS Yi f hf g.unop)) (isEtale_memberChartMap B S hS Yi f hf p.unop.2 q.unop.2 (memberHom B S
      hS Yi f hf g.unop))).map (memberChartSpaceHom B S hS Yi f hf q.unop.2 r.unop.2 (memberHom B
      S hS Yi f hf h.unop)))) (m : memberDatumObj B S hS Yi f hf D p) :
      (IsAdditiveMap.toAddMonoidHom (isAdditiveMap_memberDatumAbMap B S hS Yi f hf D q r
      h)).toZeroHom.toFun ((IsAdditiveMap.toAddMonoidHom (isAdditiveMap_memberDatumAbMap B S hS Yi f
      hf
      D p q g)).toZeroHom.toFun m) = (IsAdditiveMap.toAddMonoidHom (isAdditiveMap_memberDatumAbMap B
      S
      hS Yi f hf D p r gh)).toZeroHom.toFun m :=
  Eq.trans (toAddMonoidHom_memberDatumAbMap_comp_apply_eq_transitionEtaleForm B S hS Yi f hf D p q r
    g h m)
    (Eq.trans (memberDatumAb_comp_apply_of_eq B S hS Yi f hf D p q r g h gh hgh cc hcc m)
      (Eq.symm (toAddMonoidHom_memberDatumAbMap_apply B S hS Yi f hf D p r gh m)))

/-- The restriction maps of a descent datum compose. -/
theorem toAddMonoidHom_memberDatumAbMap_comp_apply (D : DescentDatum B S hS Yi f) (p q r :
    (MemberSite B S
      hS Yi f hf)ᵒᵖ) (g : p ⟶ q) (h : q ⟶ r) (m : memberDatumObj B S hS Yi f hf D p) :
      (IsAdditiveMap.toAddMonoidHom (isAdditiveMap_memberDatumAbMap B S hS Yi f hf D q r
      h)).toZeroHom.toFun ((IsAdditiveMap.toAddMonoidHom (isAdditiveMap_memberDatumAbMap B S hS Yi f
      hf
      D p q g)).toZeroHom.toFun m) = (IsAdditiveMap.toAddMonoidHom (isAdditiveMap_memberDatumAbMap B
      S
      hS Yi f hf D p r (g ≫ h))).toZeroHom.toFun m :=
  toAddMonoidHom_memberDatumAbMap_comp_apply_of_eq B S hS Yi f hf D p q r g h (g ≫ h) rfl _
    (heq_memberChartSpaceHom_postcomp B S hS Yi f hf p q r g h) m

end CoverDense

end AlgebraicGeometry.Space.QuasiCoherentDescent

end
