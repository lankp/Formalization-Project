/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Descent/QuasiCoherent/MemberSiteAbPresheaf.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.QuasiCoherent.MemberSiteOfPresheaf.RestrictionMap

/-!
# The two factors of the restriction maps of a descent datum

Let `D` be a descent datum of quasi-coherent modules `Fᵢ` for étale morphisms `fᵢ : Yᵢ ⟶ X`. The
site of the charts of the `fᵢ` has as objects the pairs of an index `i` and an étale chart `V` of
`Yᵢ`. The restriction map along a morphism of the site is a restriction map of a module `Fᵢ`
followed by a transition isomorphism.

## Main definitions

* `AlgebraicGeometry.Space.QuasiCoherentDescent.memberDatumAbRestrFn`: the restriction map of `Fᵢ`.
* `AlgebraicGeometry.Space.QuasiCoherentDescent.memberDatumAbTransHom`: the transition isomorphism.

## Main results

* `AlgebraicGeometry.Space.QuasiCoherentDescent.isAdditiveMap_memberDatumAbFn`: the composition is
  additive.
* `AlgebraicGeometry.Space.QuasiCoherentDescent.memberDatumAbFn_comp_apply`: the compositions are
  functorial.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace AlgebraicGeometry.Space.QuasiCoherentDescent

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
variable {I : Type v} {X : AlgebraicSpaces B S hS} (Yi : I → AlgebraicSpaces B S hS)
  (f : ∀ i, Yi i ⟶ X) (hf : ∀ i, IsEtale B S hS (f i).hom)

/-- Equal morphisms of modules have equal values. -/
theorem val_app_apply_of_eq' (C₀ : AlgebraicSpaces B S hS)
    {M N : Modules.{u, u} B S hS C₀.1 C₀.2} (A A' : M ⟶ N) (hA : A = A')
    (Z : (smallEtaleRingedSite B S hS C₀.1 C₀.2).Cᵒᵖ) (z : M.val.obj Z) :
    A.val.app Z z = A'.val.app Z z := by
  subst hA
  rfl

/-- A morphism of modules has equal values on equal sections. -/
theorem val_app_apply_congr (C₀ : AlgebraicSpaces B S hS)
    {M N : Modules.{u, u} B S hS C₀.1 C₀.2} (A : M ⟶ N)
    (Z : (smallEtaleRingedSite B S hS C₀.1 C₀.2).Cᵒᵖ) (z z' : M.val.obj Z) (hz : z = z') :
    A.val.app Z z = A.val.app Z z' := by
  subst hz
  rfl

section CoverDense

variable [(memberFunctor B S hS Yi f hf).IsCoverDense (SmallEtale.topology B S hS X.1)]

/-- The restriction of a section of `Fᵢ` along the morphism of charts given by a morphism of the
site. -/
def memberDatumAbRestrict (D : DescentDatum B S hS Yi f) (p q : (MemberSite B S hS Yi f hf)ᵒᵖ)
    (g : p ⟶ q) : ↥(memberDatumObj B S hS Yi f hf D p) →
      ↥((D.F p.unop.1).val.obj (Opposite.op (((smallEtalePostcomp B S hS (memberChartMap B S hS Yi f
      hf p.unop.2 q.unop.2 (memberHom B S hS Yi f hf g.unop)) (isEtale_memberChartMap B S hS Yi f hf
      p.unop.2 q.unop.2 (memberHom B S hS Yi f hf g.unop))).obj (chartSpaceIdChart B S hS (Yi
      q.unop.1) q.unop.2))))) :=
  fun m ↦ (ModuleCat.Hom.hom ((D.F p.unop.1).val.map (Quiver.Hom.op (X := (((smallEtalePostcomp B S
  hS (memberChartMap B S hS Yi f hf p.unop.2 q.unop.2 (memberHom B S hS Yi f hf g.unop))
  (isEtale_memberChartMap B S hS Yi f hf p.unop.2 q.unop.2 (memberHom B S hS Yi f hf g.unop))).obj
  (chartSpaceIdChart B S hS (Yi q.unop.1) q.unop.2)))) (Y := (((smallEtalePostcomp B S hS
  (memberChartMap B S hS Yi f hf p.unop.2 p.unop.2 (memberHom B S hS Yi f hf (𝟙 p).unop))
  (isEtale_memberChartMap B S hS Yi f hf p.unop.2 p.unop.2 (memberHom B S hS Yi f hf (𝟙
  p).unop))).obj (chartSpaceIdChart B S hS (Yi p.unop.1) p.unop.2)))) (memberTransitionHom B S hS Yi
  f hf p.unop.2 q.unop.2 (memberHom B S hS Yi f hf g.unop)))) m)

/-- The value of `memberDatumAbRestrict`, for equal sections. -/
theorem memberDatumAbRestrict_apply_of_eq (D : DescentDatum B S hS Yi f)
    (p q : (MemberSite B S hS Yi f hf)ᵒᵖ) (g : p ⟶ q)
    (z w : ↥(memberDatumObj B S hS Yi f hf D p)) (hzw : z = w) :
    memberDatumAbRestrict B S hS Yi f hf D p q g z =
      (ModuleCat.Hom.hom ((D.F p.unop.1).val.map (Quiver.Hom.op (X := (((smallEtalePostcomp B S hS
      (memberChartMap B S hS Yi f hf p.unop.2 q.unop.2 (memberHom B S hS Yi f hf g.unop))
      (isEtale_memberChartMap B S hS Yi f hf p.unop.2 q.unop.2 (memberHom B S hS Yi f hf
      g.unop))).obj (chartSpaceIdChart B S hS (Yi q.unop.1) q.unop.2)))) (Y := (((smallEtalePostcomp
      B S hS (memberChartMap B S hS Yi f hf p.unop.2 p.unop.2 (memberHom B S hS Yi f hf (𝟙 p).unop))
      (isEtale_memberChartMap B S hS Yi f hf p.unop.2 p.unop.2 (memberHom B S hS Yi f hf (𝟙
      p).unop))).obj (chartSpaceIdChart B S hS (Yi p.unop.1) p.unop.2)))) (memberTransitionHom B S
      hS Yi f hf p.unop.2 q.unop.2 (memberHom B S hS Yi f hf g.unop)))) w) := by
  subst hzw
  rfl

/-- The map `memberDatumAbRestrict` with values in the sections of the restriction of `Fᵢ` to étale
charts. -/
def memberDatumAbRestrFn (D : DescentDatum B S hS Yi f) (p q : (MemberSite B S hS Yi f hf)ᵒᵖ)
    (g : p ⟶ q) : ↥(memberDatumObj B S hS Yi f hf D p) →
      ↥(((etaleModulePullback.{u, u} B S hS (memberChartMap B S hS Yi f hf p.unop.2 q.unop.2
      (memberHom B S hS Yi f hf g.unop)) (isEtale_memberChartMap B S hS Yi f hf p.unop.2 q.unop.2
      (memberHom B S hS Yi f hf g.unop))).obj (D.F p.unop.1)).val.obj (Opposite.op
      (chartSpaceIdChart B S hS (Yi q.unop.1) q.unop.2))) :=
  memberDatumAbRestrict B S hS Yi f hf D p q g

/-- The value of `memberDatumAbRestrFn`, for equal sections. -/
theorem memberDatumAbRestrFn_apply_of_eq (D : DescentDatum B S hS Yi f)
    (p q : (MemberSite B S hS Yi f hf)ᵒᵖ) (g : p ⟶ q)
    (z w : ↥(memberDatumObj B S hS Yi f hf D p)) (hzw : z = w) :
    memberDatumAbRestrFn B S hS Yi f hf D p q g z =
      (ModuleCat.Hom.hom ((D.F p.unop.1).val.map (Quiver.Hom.op (X := (((smallEtalePostcomp B S hS
      (memberChartMap B S hS Yi f hf p.unop.2 q.unop.2 (memberHom B S hS Yi f hf g.unop))
      (isEtale_memberChartMap B S hS Yi f hf p.unop.2 q.unop.2 (memberHom B S hS Yi f hf
      g.unop))).obj (chartSpaceIdChart B S hS (Yi q.unop.1) q.unop.2)))) (Y := (((smallEtalePostcomp
      B S hS (memberChartMap B S hS Yi f hf p.unop.2 p.unop.2 (memberHom B S hS Yi f hf (𝟙 p).unop))
      (isEtale_memberChartMap B S hS Yi f hf p.unop.2 p.unop.2 (memberHom B S hS Yi f hf (𝟙
      p).unop))).obj (chartSpaceIdChart B S hS (Yi p.unop.1) p.unop.2)))) (memberTransitionHom B S
      hS Yi f hf p.unop.2 q.unop.2 (memberHom B S hS Yi f hf g.unop)))) w) :=
  memberDatumAbRestrict_apply_of_eq B S hS Yi f hf D p q g z w hzw

/-- The transition isomorphism of a descent datum given by a morphism of the site. -/
def memberDatumAbTransHom (D : DescentDatum B S hS Yi f) (p q : (MemberSite B S hS Yi f hf)ᵒᵖ)
    (g : p ⟶ q) :
    ((etaleModulePullback.{u, u} B S hS (memberChartMap B S hS Yi f hf p.unop.2 q.unop.2 (memberHom
    B S hS Yi f hf g.unop)) (isEtale_memberChartMap B S hS Yi f hf p.unop.2 q.unop.2 (memberHom B S
    hS Yi f hf g.unop))).obj (D.F p.unop.1) ⟶ (etaleModulePullback.{u, u} B S hS (memberChartMap B S
    hS Yi f hf q.unop.2 q.unop.2 (memberHom B S hS Yi f hf (𝟙 q).unop)) (isEtale_memberChartMap B S
    hS Yi f hf q.unop.2 q.unop.2 (memberHom B S hS Yi f hf (𝟙 q).unop))).obj (D.F q.unop.1)) :=
  (transitionEtaleForm B S hS Yi f D p.unop.1 q.unop.1 (memberChartPair B S hS Yi f hf p.unop.2
  q.unop.2 (memberHom B S hS Yi f hf g.unop)) (memberChartMap B S hS Yi f hf p.unop.2 q.unop.2
  (memberHom B S hS Yi f hf g.unop)) (memberChartMap B S hS Yi f hf q.unop.2 q.unop.2 (memberHom B S
  hS Yi f hf (𝟙 q).unop)) (isEtale_memberChartMap B S hS Yi f hf p.unop.2 q.unop.2 (memberHom B S hS
  Yi f hf g.unop)) (isEtale_memberChartMap B S hS Yi f hf q.unop.2 q.unop.2 (memberHom B S hS Yi f
  hf (𝟙 q).unop)) (memberChartPair_fst B S hS Yi f hf p.unop.2 q.unop.2 (memberHom B S hS Yi f hf
  g.unop)) (memberChartPair_snd_of_eq_id B S hS Yi f hf p.unop.2 q.unop.2 (memberHom B S hS Yi f hf
    g.unop)
  (memberHom B S hS Yi f hf (𝟙 q).unop) rfl))

omit [(memberFunctor B S hS Yi f hf).IsCoverDense (SmallEtale.topology B S hS X.obj)] in
/-- The definition of `memberDatumAbTransHom`. -/
theorem memberDatumAbTransHom_eq (D : DescentDatum B S hS Yi f)
    (p q : (MemberSite B S hS Yi f hf)ᵒᵖ) (g : p ⟶ q) :
    memberDatumAbTransHom B S hS Yi f hf D p q g =
      (transitionEtaleForm B S hS Yi f D p.unop.1 q.unop.1 (memberChartPair B S hS Yi f hf p.unop.2
      q.unop.2 (memberHom B S hS Yi f hf g.unop)) (memberChartMap B S hS Yi f hf p.unop.2 q.unop.2
      (memberHom B S hS Yi f hf g.unop)) (memberChartMap B S hS Yi f hf q.unop.2 q.unop.2 (memberHom
      B S hS Yi f hf (𝟙 q).unop)) (isEtale_memberChartMap B S hS Yi f hf p.unop.2 q.unop.2
      (memberHom B S hS Yi f hf g.unop)) (isEtale_memberChartMap B S hS Yi f hf q.unop.2 q.unop.2
      (memberHom B S hS Yi f hf (𝟙 q).unop)) (memberChartPair_fst B S hS Yi f hf p.unop.2 q.unop.2
      (memberHom B S hS Yi f hf g.unop)) (memberChartPair_snd_of_eq_id B S hS Yi f hf p.unop.2
      q.unop.2
      (memberHom B S hS Yi f hf g.unop) (memberHom B S hS Yi f hf (𝟙 q).unop) rfl)) := rfl

omit [(memberFunctor B S hS Yi f hf).IsCoverDense (SmallEtale.topology B S hS X.obj)] in
/-- The value of `memberDatumAbTransHom` on a section. -/
theorem memberDatumAbTransHom_val_app_apply (D : DescentDatum B S hS Yi f)
    (p q : (MemberSite B S hS Yi f hf)ᵒᵖ) (g : p ⟶ q)
    (y :
      ↥(((etaleModulePullback.{u, u} B S hS (memberChartMap B S hS Yi f hf p.unop.2 q.unop.2
      (memberHom B S hS Yi f hf g.unop)) (isEtale_memberChartMap B S hS Yi f hf p.unop.2 q.unop.2
      (memberHom B S hS Yi f hf g.unop))).obj (D.F p.unop.1)).val.obj (Opposite.op
      (chartSpaceIdChart B S hS (Yi q.unop.1) q.unop.2)))) :
    (memberDatumAbTransHom B S hS Yi f hf D p q g).val.app
        (Opposite.op (chartSpaceIdChart B S hS (Yi q.unop.1) q.unop.2)) y =
      (transitionEtaleForm B S hS Yi f D p.unop.1 q.unop.1 (memberChartPair B S hS Yi f hf p.unop.2
      q.unop.2 (memberHom B S hS Yi f hf g.unop)) (memberChartMap B S hS Yi f hf p.unop.2 q.unop.2
      (memberHom B S hS Yi f hf g.unop)) (memberChartMap B S hS Yi f hf q.unop.2 q.unop.2 (memberHom
      B S hS Yi f hf (𝟙 q).unop)) (isEtale_memberChartMap B S hS Yi f hf p.unop.2 q.unop.2
      (memberHom B S hS Yi f hf g.unop)) (isEtale_memberChartMap B S hS Yi f hf q.unop.2 q.unop.2
      (memberHom B S hS Yi f hf (𝟙 q).unop)) (memberChartPair_fst B S hS Yi f hf p.unop.2 q.unop.2
      (memberHom B S hS Yi f hf g.unop)) (memberChartPair_snd_of_eq_id B S hS Yi f hf p.unop.2
      q.unop.2
      (memberHom B S hS Yi f hf g.unop) (memberHom B S hS Yi f hf (𝟙 q).unop) rfl)).val.app
      (Opposite.op (chartSpaceIdChart B S hS (Yi q.unop.1) q.unop.2)) y :=
  val_app_apply_of_eq' B S hS (chartSpace B S hS (Yi q.unop.1) q.unop.2) _ _
    (memberDatumAbTransHom_eq B S hS Yi f hf D p q g)
    (Opposite.op (chartSpaceIdChart B S hS (Yi q.unop.1) q.unop.2)) y

/-- The value of the transition isomorphism on `memberDatumAbRestrFn`, for equal sections. -/
theorem memberDatumAbRestrFn_val_app_congr (D : DescentDatum B S hS Yi f)
    (p q : (MemberSite B S hS Yi f hf)ᵒᵖ) (g : p ⟶ q)
    (z w : ↥(memberDatumObj B S hS Yi f hf D p)) (hzw : z = w) :
    (transitionEtaleForm B S hS Yi f D p.unop.1 q.unop.1 (memberChartPair B S hS Yi f hf p.unop.2
    q.unop.2 (memberHom B S hS Yi f hf g.unop)) (memberChartMap B S hS Yi f hf p.unop.2 q.unop.2
    (memberHom B S hS Yi f hf g.unop)) (memberChartMap B S hS Yi f hf q.unop.2 q.unop.2 (memberHom B
    S hS Yi f hf (𝟙 q).unop)) (isEtale_memberChartMap B S hS Yi f hf p.unop.2 q.unop.2 (memberHom B
    S hS Yi f hf g.unop)) (isEtale_memberChartMap B S hS Yi f hf q.unop.2 q.unop.2 (memberHom B S hS
    Yi f hf (𝟙 q).unop)) (memberChartPair_fst B S hS Yi f hf p.unop.2 q.unop.2 (memberHom B S hS Yi
    f hf g.unop)) (memberChartPair_snd_of_eq_id B S hS Yi f hf p.unop.2 q.unop.2 (memberHom B S hS
    Yi f hf
    g.unop) (memberHom B S hS Yi f hf (𝟙 q).unop) rfl)).val.app (Opposite.op (chartSpaceIdChart B S
    hS (Yi q.unop.1) q.unop.2)) (memberDatumAbRestrFn B S hS Yi f hf D p q g z) =
      (transitionEtaleForm B S hS Yi f D p.unop.1 q.unop.1 (memberChartPair B S hS Yi f hf p.unop.2
      q.unop.2 (memberHom B S hS Yi f hf g.unop)) (memberChartMap B S hS Yi f hf p.unop.2 q.unop.2
      (memberHom B S hS Yi f hf g.unop)) (memberChartMap B S hS Yi f hf q.unop.2 q.unop.2 (memberHom
      B S hS Yi f hf (𝟙 q).unop)) (isEtale_memberChartMap B S hS Yi f hf p.unop.2 q.unop.2
      (memberHom B S hS Yi f hf g.unop)) (isEtale_memberChartMap B S hS Yi f hf q.unop.2 q.unop.2
      (memberHom B S hS Yi f hf (𝟙 q).unop)) (memberChartPair_fst B S hS Yi f hf p.unop.2 q.unop.2
      (memberHom B S hS Yi f hf g.unop)) (memberChartPair_snd_of_eq_id B S hS Yi f hf p.unop.2
      q.unop.2
      (memberHom B S hS Yi f hf g.unop) (memberHom B S hS Yi f hf (𝟙 q).unop) rfl)).val.app
      (Opposite.op (chartSpaceIdChart B S hS (Yi q.unop.1) q.unop.2)) (ModuleCat.Hom.hom ((D.F
      p.unop.1).val.map (Quiver.Hom.op (X := (((smallEtalePostcomp B S hS (memberChartMap B S hS Yi
      f hf p.unop.2 q.unop.2 (memberHom B S hS Yi f hf g.unop)) (isEtale_memberChartMap B S hS Yi f
      hf p.unop.2 q.unop.2 (memberHom B S hS Yi f hf g.unop))).obj (chartSpaceIdChart B S hS (Yi
      q.unop.1) q.unop.2)))) (Y := (((smallEtalePostcomp B S hS (memberChartMap B S hS Yi f hf
      p.unop.2 p.unop.2 (memberHom B S hS Yi f hf (𝟙 p).unop)) (isEtale_memberChartMap B S hS Yi f
      hf p.unop.2 p.unop.2 (memberHom B S hS Yi f hf (𝟙 p).unop))).obj (chartSpaceIdChart B S hS (Yi
      p.unop.1) p.unop.2)))) (memberTransitionHom B S hS Yi f hf p.unop.2 q.unop.2 (memberHom B S hS
      Yi f hf g.unop)))) w) :=
  val_app_apply_congr B S hS (chartSpace B S hS (Yi q.unop.1) q.unop.2)
    (transitionEtaleForm B S hS Yi f D p.unop.1 q.unop.1 (memberChartPair B S hS Yi f hf p.unop.2
    q.unop.2 (memberHom B S hS Yi f hf g.unop)) (memberChartMap B S hS Yi f hf p.unop.2 q.unop.2
    (memberHom B S hS Yi f hf g.unop)) (memberChartMap B S hS Yi f hf q.unop.2 q.unop.2 (memberHom B
    S hS Yi f hf (𝟙 q).unop)) (isEtale_memberChartMap B S hS Yi f hf p.unop.2 q.unop.2 (memberHom B
    S hS Yi f hf g.unop)) (isEtale_memberChartMap B S hS Yi f hf q.unop.2 q.unop.2 (memberHom B S hS
    Yi f hf (𝟙 q).unop)) (memberChartPair_fst B S hS Yi f hf p.unop.2 q.unop.2 (memberHom B S hS Yi
    f hf g.unop)) (memberChartPair_snd_of_eq_id B S hS Yi f hf p.unop.2 q.unop.2 (memberHom B S hS
    Yi f hf
    g.unop) (memberHom B S hS Yi f hf (𝟙 q).unop) rfl))
    (Opposite.op (chartSpaceIdChart B S hS (Yi q.unop.1) q.unop.2)) _ _
    (memberDatumAbRestrFn_apply_of_eq B S hS Yi f hf D p q g z w hzw)

/-- `toAddMonoidHom_memberDatumAbMap_apply` from right to left. -/
theorem toAddMonoidHom_memberDatumAbMap_apply_symm (D : DescentDatum B S hS Yi f)
    (p q : (MemberSite B S hS Yi f hf)ᵒᵖ) (g : p ⟶ q)
    (w : ↥(memberDatumObj B S hS Yi f hf D p)) :
    (transitionEtaleForm B S hS Yi f D p.unop.1 q.unop.1 (memberChartPair B S hS Yi f hf p.unop.2
    q.unop.2 (memberHom B S hS Yi f hf g.unop)) (memberChartMap B S hS Yi f hf p.unop.2 q.unop.2
    (memberHom B S hS Yi f hf g.unop)) (memberChartMap B S hS Yi f hf q.unop.2 q.unop.2 (memberHom B
    S hS Yi f hf (𝟙 q).unop)) (isEtale_memberChartMap B S hS Yi f hf p.unop.2 q.unop.2 (memberHom B
    S hS Yi f hf g.unop)) (isEtale_memberChartMap B S hS Yi f hf q.unop.2 q.unop.2 (memberHom B S hS
    Yi f hf (𝟙 q).unop)) (memberChartPair_fst B S hS Yi f hf p.unop.2 q.unop.2 (memberHom B S hS Yi
    f hf g.unop)) (memberChartPair_snd_of_eq_id B S hS Yi f hf p.unop.2 q.unop.2 (memberHom B S hS
    Yi f hf
    g.unop) (memberHom B S hS Yi f hf (𝟙 q).unop) rfl)).val.app (Opposite.op (chartSpaceIdChart B S
    hS (Yi q.unop.1) q.unop.2)) (ModuleCat.Hom.hom ((D.F p.unop.1).val.map (Quiver.Hom.op (X :=
    (((smallEtalePostcomp B S hS (memberChartMap B S hS Yi f hf p.unop.2 q.unop.2 (memberHom B S hS
    Yi f hf g.unop)) (isEtale_memberChartMap B S hS Yi f hf p.unop.2 q.unop.2 (memberHom B S hS Yi f
    hf g.unop))).obj (chartSpaceIdChart B S hS (Yi q.unop.1) q.unop.2)))) (Y :=
    (((smallEtalePostcomp B S hS (memberChartMap B S hS Yi f hf p.unop.2 p.unop.2 (memberHom B S hS
    Yi f hf (𝟙 p).unop)) (isEtale_memberChartMap B S hS Yi f hf p.unop.2 p.unop.2 (memberHom B S hS
    Yi f hf (𝟙 p).unop))).obj (chartSpaceIdChart B S hS (Yi p.unop.1) p.unop.2))))
    (memberTransitionHom B S hS Yi f hf p.unop.2 q.unop.2 (memberHom B S hS Yi f hf g.unop)))) w) =
      (IsAdditiveMap.toAddMonoidHom
        (isAdditiveMap_memberDatumAbMap B S hS Yi f hf D p q g)).toZeroHom.toFun w :=
  Eq.symm (toAddMonoidHom_memberDatumAbMap_apply B S hS Yi f hf D p q g w)

/-- The transition isomorphism on `memberDatumAbRestrFn` is the homomorphism of
`isAdditiveMap_memberDatumAbMap`. -/
theorem memberDatumAbRestrFn_val_app_eq_toAddMonoidHom (D : DescentDatum B S hS Yi f)
    (p q : (MemberSite B S hS Yi f hf)ᵒᵖ) (g : p ⟶ q)
    (z w : ↥(memberDatumObj B S hS Yi f hf D p)) (hzw : z = w) :
    (transitionEtaleForm B S hS Yi f D p.unop.1 q.unop.1 (memberChartPair B S hS Yi f hf p.unop.2
    q.unop.2 (memberHom B S hS Yi f hf g.unop)) (memberChartMap B S hS Yi f hf p.unop.2 q.unop.2
    (memberHom B S hS Yi f hf g.unop)) (memberChartMap B S hS Yi f hf q.unop.2 q.unop.2 (memberHom B
    S hS Yi f hf (𝟙 q).unop)) (isEtale_memberChartMap B S hS Yi f hf p.unop.2 q.unop.2 (memberHom B
    S hS Yi f hf g.unop)) (isEtale_memberChartMap B S hS Yi f hf q.unop.2 q.unop.2 (memberHom B S hS
    Yi f hf (𝟙 q).unop)) (memberChartPair_fst B S hS Yi f hf p.unop.2 q.unop.2 (memberHom B S hS Yi
    f hf g.unop)) (memberChartPair_snd_of_eq_id B S hS Yi f hf p.unop.2 q.unop.2 (memberHom B S hS
    Yi f hf
    g.unop) (memberHom B S hS Yi f hf (𝟙 q).unop) rfl)).val.app (Opposite.op (chartSpaceIdChart B S
    hS (Yi q.unop.1) q.unop.2)) (memberDatumAbRestrFn B S hS Yi f hf D p q g z) =
      (IsAdditiveMap.toAddMonoidHom
        (isAdditiveMap_memberDatumAbMap B S hS Yi f hf D p q g)).toZeroHom.toFun w :=
  Eq.trans (memberDatumAbRestrFn_val_app_congr B S hS Yi f hf D p q g z w hzw)
    (toAddMonoidHom_memberDatumAbMap_apply_symm B S hS Yi f hf D p q g w)

/-- The composition of `memberDatumAbRestrFn` and `memberDatumAbTransHom` is the homomorphism of
`isAdditiveMap_memberDatumAbMap`. -/
theorem memberDatumAbNamedRead_eq_toAddMonoidHom (D : DescentDatum B S hS Yi f)
    (p q : (MemberSite B S hS Yi f hf)ᵒᵖ) (g : p ⟶ q)
    (z w : ↥(memberDatumObj B S hS Yi f hf D p)) (hzw : z = w) :
    (memberDatumAbTransHom B S hS Yi f hf D p q g).val.app (Opposite.op (chartSpaceIdChart B S hS
    (Yi q.unop.1) q.unop.2)) (memberDatumAbRestrFn B S hS Yi f hf D p q g z) =
      (IsAdditiveMap.toAddMonoidHom (isAdditiveMap_memberDatumAbMap B S hS Yi f hf D p q
      g)).toZeroHom.toFun w :=
  Eq.trans (memberDatumAbTransHom_val_app_apply B S hS Yi f hf D p q g
      (memberDatumAbRestrFn B S hS Yi f hf D p q g z))
    (memberDatumAbRestrFn_val_app_eq_toAddMonoidHom B S hS Yi f hf D p q g z w hzw)

/-- The composition of `memberDatumAbRestrFn` and `memberDatumAbTransHom` is additive. -/
theorem isAdditiveMap_memberDatumAbFn (D : DescentDatum B S hS Yi f)
    (p q : (MemberSite B S hS Yi f hf)ᵒᵖ) (g : p ⟶ q) :
    IsAdditiveMap (M := ↥(memberDatumObj B S hS Yi f hf D p))
      (N := ↥(memberDatumObj B S hS Yi f hf D q))
      (fun m ↦ (memberDatumAbTransHom B S hS Yi f hf D p q g).val.app (Opposite.op
      (chartSpaceIdChart B S hS (Yi q.unop.1) q.unop.2)) (memberDatumAbRestrFn B S hS Yi f hf D p q
      g m)) :=
  ⟨val_app_apply_zero _ _ (moduleCat_hom_apply_zero _),
      fun x y ↦ val_app_apply_add _ _ _ _ (moduleCat_hom_apply_add _ x y)⟩

/-- The homomorphisms of `isAdditiveMap_memberDatumAbFn` and `isAdditiveMap_memberDatumAbMap`
agree, for equal sections. -/
theorem memberDatumAbFn_apply_of_eq (D : DescentDatum B S hS Yi f)
    (p q : (MemberSite B S hS Yi f hf)ᵒᵖ) (g : p ⟶ q)
    (z w : ↥(memberDatumObj B S hS Yi f hf D p)) (hzw : z = w) :
    (IsAdditiveMap.toAddMonoidHom (isAdditiveMap_memberDatumAbFn B S hS Yi f hf D p q
    g)).toZeroHom.toFun
    z =
      (IsAdditiveMap.toAddMonoidHom (isAdditiveMap_memberDatumAbMap B S hS Yi f hf D p q
      g)).toZeroHom.toFun w :=
  Eq.trans (IsAdditiveMap.toAddMonoidHom_apply _ z)
    (memberDatumAbNamedRead_eq_toAddMonoidHom B S hS Yi f hf D p q g z w hzw)

/-- The homomorphisms of `isAdditiveMap_memberDatumAbFn` and `isAdditiveMap_memberDatumAbMap`
agree. -/
theorem memberDatumAbFn_apply (D : DescentDatum B S hS Yi f)
    (p q : (MemberSite B S hS Yi f hf)ᵒᵖ) (g : p ⟶ q)
    (m : ↥(memberDatumObj B S hS Yi f hf D p)) :
    (IsAdditiveMap.toAddMonoidHom (isAdditiveMap_memberDatumAbFn B S hS Yi f hf D p q
    g)).toZeroHom.toFun
    m =
      (IsAdditiveMap.toAddMonoidHom (isAdditiveMap_memberDatumAbMap B S hS Yi f hf D p q
      g)).toZeroHom.toFun m :=
  memberDatumAbFn_apply_of_eq B S hS Yi f hf D p q g m m rfl

/-- The homomorphism of `isAdditiveMap_memberDatumAbFn` for an identity is the identity. -/
theorem memberDatumAbFn_id_apply (D : DescentDatum B S hS Yi f)
    (p : (MemberSite B S hS Yi f hf)ᵒᵖ) (m : ↥(memberDatumObj B S hS Yi f hf D p)) :
    (IsAdditiveMap.toAddMonoidHom (isAdditiveMap_memberDatumAbFn B S hS Yi f hf D p p (𝟙
    p))).toZeroHom.toFun m = m :=
  Eq.trans (memberDatumAbFn_apply B S hS Yi f hf D p p (𝟙 p) m)
    (toAddMonoidHom_memberDatumAbMap_id_apply B S hS Yi f hf D p m)

/-- The homomorphisms of `isAdditiveMap_memberDatumAbFn` compose. -/
theorem memberDatumAbFn_comp_apply (D : DescentDatum B S hS Yi f)
    (p q r : (MemberSite B S hS Yi f hf)ᵒᵖ) (g : p ⟶ q) (h : q ⟶ r)
    (m : ↥(memberDatumObj B S hS Yi f hf D p)) :
    (IsAdditiveMap.toAddMonoidHom (isAdditiveMap_memberDatumAbFn B S hS Yi f hf D q r
    h)).toZeroHom.toFun
    ((IsAdditiveMap.toAddMonoidHom (isAdditiveMap_memberDatumAbFn B S hS Yi f hf D p q
    g)).toZeroHom.toFun
    m) =
      (IsAdditiveMap.toAddMonoidHom (isAdditiveMap_memberDatumAbFn B S hS Yi f hf D p r (g ≫
      h))).toZeroHom.toFun m :=
  Eq.trans (memberDatumAbFn_apply_of_eq B S hS Yi f hf D q r h _ _
      (memberDatumAbFn_apply B S hS Yi f hf D p q g m))
    (Eq.trans (toAddMonoidHom_memberDatumAbMap_comp_apply B S hS Yi f hf D p q r g h m)
      (Eq.symm (memberDatumAbFn_apply B S hS Yi f hf D p r (g ≫ h) m)))

end CoverDense

end AlgebraicGeometry.Space.QuasiCoherentDescent

end
