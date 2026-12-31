/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Descent/QuasiCoherent/MemberSiteDiagonal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.QuasiCoherent.MemberSiteAbFunctor
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.QuasiCoherent.MemberSiteInclusion

/-!
# The presheaf of a descent datum on the charts of one member

Let `D` be a descent datum of quasi-coherent modules `Fᵢ` for étale morphisms `fᵢ : Yᵢ ⟶ X`. The
site of the charts of the `fᵢ` has as objects the pairs of an index `i` and an étale chart `V` of
`Yᵢ`.

## Main results

* `AlgebraicGeometry.Space.QuasiCoherentDescent.memberDatumAbFunctor_map_memberDiagHom_eq`: along a
  morphism of charts of `Yᵢ`, the restriction map of the presheaf of a descent datum is that of
  `Fᵢ`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace AlgebraicGeometry.Space.QuasiCoherentDescent

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- Two morphisms of charts from equal charts with equal underlying morphisms of schemes are equal.
-/
theorem heq_hom_of_heq_left {Z : AlgebraicSpaces B S hS} {V : SmallEtale B S hS Z.1}
    (W₁ W₂ : SmallEtale B S hS Z.1) (hW : W₁ = W₂) (b₁ : W₁ ⟶ V) (b₂ : W₂ ⟶ V)
    (hb : HEq b₁.hom.left b₂.hom.left) : HEq b₁ b₂ := by
  subst hW
  exact heq_of_eq (ObjectProperty.hom_ext _ (CostructuredArrow.hom_ext _ _ (eq_of_heq hb)))

/-- The restrictions of a section along equal morphisms of charts are equal. -/
theorem val_map_heq_of_heq {Z : AlgebraicSpaces B S hS}
    (M : Modules.{u, u} B S hS Z.1 Z.2) {V : SmallEtale B S hS Z.1}
    (W₁ W₂ : SmallEtale B S hS Z.1) (hW : W₁ = W₂) (b₁ : W₁ ⟶ V) (b₂ : W₂ ⟶ V)
    (hb : HEq b₁ b₂) (m : M.val.obj (Opposite.op V)) :
    HEq (ModuleCat.Hom.hom (M.val.map b₁.op) m)
      (ModuleCat.Hom.hom (M.val.map b₂.op) m) := by
  subst hW
  obtain rfl := eq_of_heq hb
  rfl

/-- A morphism of modules that is an identity fixes each section. -/
theorem val_app_apply_heq_of_heq_id (C₀ : AlgebraicSpaces B S hS)
    {M N : Modules.{u, u} B S hS C₀.1 C₀.2} (A : M ⟶ N) (hMN : M = N) (hA : HEq A (𝟙 N))
    {Z : (smallEtaleRingedSite B S hS C₀.1 C₀.2).Cᵒᵖ} (z : M.val.obj Z) {γ : Type u} (t : γ)
    (hzt : HEq z t) : HEq (A.val.app Z z) t := by
  subst hMN
  exact HEq.trans (heq_of_eq (val_app_apply_of_eq_id B S hS C₀ A (eq_of_heq hA) z)) hzt

variable {I : Type v} {X : AlgebraicSpaces B S hS} (Yi : I → AlgebraicSpaces B S hS)
  (f : ∀ i, Yi i ⟶ X)

/-- The étale restrictions of two component modules of a descent datum along two heterogeneously
equal étale morphisms are equal. -/
theorem etaleModulePullback_obj_congr (D : DescentDatum B S hS Yi f)
    {T : AlgebraicSpaces B S hS} (i j : I) (hij : i = j) (L₁ : T ⟶ Yi i) (L₂ : T ⟶ Yi j)
    (e₁ : IsEtale B S hS L₁.hom) (e₂ : IsEtale B S hS L₂.hom) (hL : HEq L₁ L₂) :
    (etaleModulePullback.{u, u} B S hS L₁ e₁).obj (D.F i) =
      (etaleModulePullback.{u, u} B S hS L₂ e₂).obj (D.F j) := by
  subst hij
  obtain rfl := eq_of_heq hL
  rfl

/-- The transition isomorphism of a descent datum for two equal morphisms to `Yᵢ` is the identity.
-/
theorem heq_transitionEtaleForm_id (D : DescentDatum B S hS Yi f)
    {T : AlgebraicSpaces B S hS} (i j : I) (hij : i = j) (v : T ⟶ pair B S hS Yi f i j)
    (L₁ : T ⟶ Yi i) (L₂ : T ⟶ Yi j) (e₁ : IsEtale B S hS L₁.hom) (e₂ : IsEtale B S hS L₂.hom)
    (c₁ : v ≫ pairFst B S hS Yi f i j = L₁) (c₂ : v ≫ pairSnd B S hS Yi f i j = L₂)
    (hL : HEq L₁ L₂) :
    HEq (transitionEtaleForm B S hS Yi f D i j v L₁ L₂ e₁ e₂ c₁ c₂)
      (𝟙 ((etaleModulePullback.{u, u} B S hS L₂ e₂).obj (D.F j))) := by
  subst hij
  obtain rfl := eq_of_heq hL
  exact heq_of_eq (transitionEtaleForm_id B S hS Yi f D i v L₁ e₁ c₁ c₂)

variable (hf : ∀ i, IsEtale B S hS (f i).hom)

/-- For a morphism of charts of `Yᵢ`, the two morphisms to `Yᵢ` from the algebraic space of the
first chart are equal. -/
theorem memberChartMap_memberDiagHom {i : I} {W V : SmallEtale B S hS (Yi i).1} (g : W ⟶ V)
    (k' : (smallEtalePostcomp B S hS (f i) (hf i)).obj W ⟶
      (smallEtalePostcomp B S hS (f i) (hf i)).obj W)
    (hk' : k' = 𝟙 ((smallEtalePostcomp B S hS (f i) (hf i)).obj W)) :
    memberChartMap B S hS Yi f hf V W (memberDiagHom B S hS Yi f hf g).hom =
      memberChartMap B S hS Yi f hf W W k' := by
  subst hk'
  exact ObjectProperty.hom_ext _ ((CostructuredArrow.w g.hom).trans
    (SmallEtale.map_id_comp_eq yoneda _).symm)

/-- The chart of a member that a diagonal arrow of the site of the charts of the members induces is
the source chart of that arrow. -/
theorem memberTransitionChart_memberDiagHom {i : I} {W V : SmallEtale B S hS (Yi i).1}
    (a : W ⟶ V) :
    memberTransitionChart B S hS Yi f hf V W (memberDiagHom B S hS Yi f hf a).hom = W :=
  smallEtalePostcomp_obj_congr B S hS
    (isEtale_memberChartMap B S hS Yi f hf V W (memberDiagHom B S hS Yi f hf a).hom)
    (isEtale_memberChartMap B S hS Yi f hf W W
      (𝟙 ((smallEtalePostcomp B S hS (f i) (hf i)).obj W)))
    (memberChartMap_memberDiagHom B S hS Yi f hf a _ rfl)
    (chartSpaceIdChart B S hS (Yi i) W)

/-- The morphism of charts that a diagonal arrow induces is that arrow's own morphism of charts. -/
theorem heq_memberTransitionHom_memberDiagHom {i : I} {W V : SmallEtale B S hS (Yi i).1}
    (a : W ⟶ V) :
    HEq (memberTransitionHom B S hS Yi f hf V W (memberDiagHom B S hS Yi f hf a).hom) a :=
  heq_hom_of_heq_left B S hS _ _
    (memberTransitionChart_memberDiagHom B S hS Yi f hf a) _ a (heq_of_eq rfl)

section CoverDense

variable [(memberFunctor B S hS Yi f hf).IsCoverDense (SmallEtale.topology B S hS X.1)]

omit [(memberFunctor B S hS Yi f hf).IsCoverDense (SmallEtale.topology B S hS X.1)] in
/-- The restriction of a section along the morphism of charts a diagonal arrow induces is its
restriction along that arrow's own morphism of charts. -/
theorem heq_val_map_memberTransitionHom (D : DescentDatum B S hS Yi f) {i : I}
    {W V : SmallEtale B S hS (Yi i).1} (a : W ⟶ V)
    (m : (D.F i).val.obj (Opposite.op V)) :
    HEq (ModuleCat.Hom.hom ((D.F i).val.map
          (memberTransitionHom B S hS Yi f hf V W
            (memberDiagHom B S hS Yi f hf a).hom).op) m)
      (ModuleCat.Hom.hom ((D.F i).val.map a.op) m) :=
  val_map_heq_of_heq B S hS (D.F i) _ _ (memberTransitionChart_memberDiagHom B S hS Yi f hf a)
    _ a (heq_memberTransitionHom_memberDiagHom B S hS Yi f hf a) m

/-- The reading of the restriction map of the presheaf of abelian groups of a descent datum, as a
heterogeneous equation. -/
theorem heq_memberDatumAbFunctor_map_apply (D : DescentDatum B S hS Yi f)
    (p q : (MemberSite B S hS Yi f hf)ᵒᵖ) (g : p ⟶ q)
    (m : ↥(memberDatumObj B S hS Yi f hf D p)) :
    HEq ((memberFunctorOfLaws B S hS Yi f hf
        (isAdditiveFunctorial_memberDatumAb B S hS Yi f hf D)).map g m)
      ((memberDatumAbTransHom B S hS Yi f hf D p q g).val.app
        (Opposite.op (chartSpaceIdChart B S hS (Yi q.unop.1) q.unop.2))
        (memberDatumAbRestrFn B S hS Yi f hf D p q g m)) :=
  heq_of_eq (memberDatumAbFunctor_map_apply B S hS Yi f hf D p q g m)

/-- The restriction map of the presheaf of abelian groups of a descent datum along an arrow of the
site whose two legs agree is plain restriction inside the component module of the target member. -/
theorem heq_memberDatumAbFunctor_map_of_leg_eq (D : DescentDatum B S hS Yi f)
    (p q : (MemberSite B S hS Yi f hf)ᵒᵖ) (g : p ⟶ q)
    (m : ↥(memberDatumObj B S hS Yi f hf D p)) {γ : Type u} (t : γ)
    (hi : p.unop.1 = q.unop.1)
    (hleg : HEq (memberChartMap B S hS Yi f hf p.unop.2 q.unop.2
          (memberHom B S hS Yi f hf g.unop))
      (memberChartMap B S hS Yi f hf q.unop.2 q.unop.2
          (memberHom B S hS Yi f hf (𝟙 q).unop)))
    (ht : HEq (ModuleCat.Hom.hom ((D.F p.unop.1).val.map
        (memberTransitionHom B S hS Yi f hf p.unop.2 q.unop.2
          (memberHom B S hS Yi f hf g.unop)).op) m) t) :
    HEq ((memberFunctorOfLaws B S hS Yi f hf
        (isAdditiveFunctorial_memberDatumAb B S hS Yi f hf D)).map g m) t := by
  refine (heq_memberDatumAbFunctor_map_apply B S hS Yi f hf D p q g m).trans ?_
  refine (heq_of_eq ((memberDatumAbTransHom_val_app_apply B S hS Yi f hf D p q g
      (memberDatumAbRestrFn B S hS Yi f hf D p q g m)).trans
    (memberDatumAbRestrFn_val_app_congr B S hS Yi f hf D p q g m m rfl))).trans ?_
  refine val_app_apply_heq_of_heq_id B S hS
    (chartSpace B S hS (Yi q.unop.1) q.unop.2) _ ?_ ?_ _ _ ht
  · exact etaleModulePullback_obj_congr B S hS Yi f D _ _ hi _ _ _ _ hleg
  · exact heq_transitionEtaleForm_id B S hS Yi f D _ _ hi _ _ _ _ _ _ _ hleg

/-- The restriction map of the presheaf of abelian groups of a descent datum along a diagonal arrow
is plain restriction inside the component module of that member, as a heterogeneous equation. -/
theorem heq_memberDatumAbFunctor_map_memberDiagHom (D : DescentDatum B S hS Yi f)
    {i : I} {W V : SmallEtale B S hS (Yi i).1} (a : W ⟶ V)
    (m : ↥((memberFunctorOfLaws B S hS Yi f hf
        (isAdditiveFunctorial_memberDatumAb B S hS Yi f hf D)).obj
      (Opposite.op (memberPair B S hS Yi f hf i V))))
    {γ : Type u} (t : γ)
    (ht : HEq (ModuleCat.Hom.hom ((D.F i).val.map a.op) m) t) :
    HEq ((memberFunctorOfLaws B S hS Yi f hf
        (isAdditiveFunctorial_memberDatumAb B S hS Yi f hf D)).map
        (memberDiagHom B S hS Yi f hf a).op m) t :=
  heq_memberDatumAbFunctor_map_of_leg_eq B S hS Yi f hf D _ _
    (memberDiagHom B S hS Yi f hf a).op m t rfl
    (heq_of_eq (memberChartMap_memberDiagHom B S hS Yi f hf a _ rfl))
    (HEq.trans (heq_val_map_memberTransitionHom B S hS Yi f hf D a m) ht)

/-- The restriction map of the presheaf of a descent datum along a morphism of charts of `Yᵢ` is
that of `Fᵢ`. -/
theorem memberDatumAbFunctor_map_memberDiagHom (D : DescentDatum B S hS Yi f)
    {i : I} {W V : SmallEtale B S hS (Yi i).1} (a : W ⟶ V)
    (m : ↥((memberFunctorOfLaws B S hS Yi f hf
        (isAdditiveFunctorial_memberDatumAb B S hS Yi f hf D)).obj
      (Opposite.op (memberPair B S hS Yi f hf i V)))) :
    @Eq ↥((memberFunctorOfLaws B S hS Yi f hf
        (isAdditiveFunctorial_memberDatumAb B S hS Yi f hf D)).obj
        (Opposite.op (memberPair B S hS Yi f hf i W)))
      ((memberFunctorOfLaws B S hS Yi f hf
          (isAdditiveFunctorial_memberDatumAb B S hS Yi f hf D)).map
        (memberDiagHom B S hS Yi f hf a).op m)
      (ModuleCat.Hom.hom ((D.F i).val.map a.op) m) :=
  eq_of_heq (heq_memberDatumAbFunctor_map_memberDiagHom B S hS Yi f hf D a m _ (HEq.refl _))

/-- `memberDatumAbFunctor_map_memberDiagHom` as an equality of homomorphisms. -/
theorem memberDatumAbFunctor_map_memberDiagHom_eq (D : DescentDatum B S hS Yi f)
    {i : I} {W V : SmallEtale B S hS (Yi i).1} (a : W ⟶ V) :
    (memberFunctorOfLaws B S hS Yi f hf
        (isAdditiveFunctorial_memberDatumAb B S hS Yi f hf D)).map
          (memberDiagHom B S hS Yi f hf a).op =
      (D.F i).val.presheaf.map a.op :=
  AddCommGrpCat.hom_ext (AddMonoidHom.ext fun m ↦
    memberDatumAbFunctor_map_memberDiagHom B S hS Yi f hf D a m)

end CoverDense

end AlgebraicGeometry.Space.QuasiCoherentDescent

end
