/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Descent/QuasiCoherent/MemberSiteAbFunctor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.QuasiCoherent.MemberSiteAbPresheaf

/-!
# The presheaf of abelian groups of a descent datum

Let `D` be a descent datum of quasi-coherent modules `Fᵢ` for étale morphisms `fᵢ : Yᵢ ⟶ X`. The
site of the charts of the `fᵢ` has as objects the pairs of an index `i` and an étale chart `V` of
`Yᵢ`.

## Main definitions

* `AlgebraicGeometry.Space.QuasiCoherentDescent.IsAdditiveFunctorial`: maps between abelian groups
  for all morphisms of the site are additive and functorial.
* `AlgebraicGeometry.Space.QuasiCoherentDescent.memberFunctorOfLaws`: the presheaf of abelian
  groups given by such maps.

## Main results

* `AlgebraicGeometry.Space.QuasiCoherentDescent.isAdditiveFunctorial_memberDatumAb`: the
  restriction maps of a descent datum are additive and functorial.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace AlgebraicGeometry.Space.QuasiCoherentDescent

/-- An additive map takes equal elements to equal values. -/
theorem addMonoidHomFun_congr {M N : Type u} [AddCommGroup M] [AddCommGroup N] (A : M →+ N)
    (z w : M) (h : z = w) : A.toZeroHom.toFun z = A.toZeroHom.toFun w := by
  subst h
  rfl

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
variable {I : Type v} {X : AlgebraicSpaces B S hS} (Yi : I → AlgebraicSpaces B S hS)
  (f : ∀ i, Yi i ⟶ X) (hf : ∀ i, IsEtale B S hS (f i).hom)

/-- Maps between the abelian groups of a family over the objects of the site, one for each
morphism, that are additive and functorial. -/
structure IsAdditiveFunctorial (obj : (MemberSite B S hS Yi f hf)ᵒᵖ → Type u)
    (instA : ∀ p, AddCommGroup (obj p))
    (Fn : ∀ p q : (MemberSite B S hS Yi f hf)ᵒᵖ, (p ⟶ q) → (obj p → obj q)) : Prop where
  /-- Each map is additive. -/
  additive : ∀ (p q : (MemberSite B S hS Yi f hf)ᵒᵖ) (g : p ⟶ q),
    @IsAdditiveMap (obj p) (obj q) (instA p) (instA q) (Fn p q g)
  /-- The map of an identity is the identity. -/
  id_apply : ∀ (p : (MemberSite B S hS Yi f hf)ᵒᵖ) (m : obj p), Fn p p (𝟙 p) m = m
  /-- The maps compose, with a name for the first value. -/
  comp_apply : ∀ (p q r : (MemberSite B S hS Yi f hf)ᵒᵖ) (g : p ⟶ q) (h : q ⟶ r) (m : obj p)
    (y : obj q), Fn p q g m = y → Fn q r h y = Fn p r (g ≫ h) m

/-- The presheaf of abelian groups given by additive and functorial maps. -/
def memberFunctorOfLaws {obj : (MemberSite B S hS Yi f hf)ᵒᵖ → Type u}
    {instA : ∀ p, AddCommGroup (obj p)}
    {Fn : ∀ p q : (MemberSite B S hS Yi f hf)ᵒᵖ, (p ⟶ q) → (obj p → obj q)}
    (hL : IsAdditiveFunctorial B S hS Yi f hf obj instA Fn) :
    (MemberSite B S hS Yi f hf)ᵒᵖ ⥤ AddCommGrpCat.{u} where
  obj p := @AddCommGrpCat.of (obj p) (instA p)
  map {p q} g := AddCommGrpCat.ofHom (IsAdditiveMap.toAddMonoidHom (hL.additive p q g))
  map_id p := @addCommGrpCat_ofHom_eq_id (obj p) (instA p) _ fun m ↦
    Eq.trans (IsAdditiveMap.toAddMonoidHom_apply (hL.additive p p (𝟙 p)) m) (hL.id_apply p m)
  map_comp {p q r} g h :=
    @addCommGrpCat_ofHom_eq_comp (obj p) (obj q) (obj r) (instA p) (instA q) (instA r) _ _ _
      fun m ↦ Eq.trans (IsAdditiveMap.toAddMonoidHom_apply (hL.additive q r h) _)
        (Eq.trans (hL.comp_apply p q r g h m _
            (Eq.symm (IsAdditiveMap.toAddMonoidHom_apply (hL.additive p q g) m)))
          (Eq.symm (IsAdditiveMap.toAddMonoidHom_apply (hL.additive p r (g ≫ h)) m)))

/-- The restriction maps of `memberFunctorOfLaws` are the given maps. -/
theorem memberFunctorOfLaws_map_apply {obj : (MemberSite B S hS Yi f hf)ᵒᵖ → Type u}
    {instA : ∀ p, AddCommGroup (obj p)}
    {Fn : ∀ p q : (MemberSite B S hS Yi f hf)ᵒᵖ, (p ⟶ q) → (obj p → obj q)}
    (hL : IsAdditiveFunctorial B S hS Yi f hf obj instA Fn) (p q : (MemberSite B S hS Yi f hf)ᵒᵖ)
    (g : p ⟶ q) (m : obj p) :
    (memberFunctorOfLaws B S hS Yi f hf hL).map g m = Fn p q g m :=
  rfl

section CoverDense

variable [(memberFunctor B S hS Yi f hf).IsCoverDense (SmallEtale.topology B S hS X.1)]

/-- The restriction map of a descent datum has the values of the homomorphism of
`isAdditiveMap_memberDatumAbFn`. -/
theorem memberDatumAbFnRaw_eq_bundled (D : DescentDatum B S hS Yi f)
    (p q : (MemberSite B S hS Yi f hf)ᵒᵖ) (g : p ⟶ q)
    (m : ↥(memberDatumObj B S hS Yi f hf D p)) :
    (memberDatumAbTransHom B S hS Yi f hf D p q g).val.app
        (Opposite.op (chartSpaceIdChart B S hS (Yi q.unop.1) q.unop.2))
        (memberDatumAbRestrFn B S hS Yi f hf D p q g m) =
      (IsAdditiveMap.toAddMonoidHom
        (isAdditiveMap_memberDatumAbFn B S hS Yi f hf D p q g)).toZeroHom.toFun m :=
  Eq.symm (IsAdditiveMap.toAddMonoidHom_apply _ m)

/-- The restriction map of a descent datum along an identity fixes each section. -/
theorem memberDatumAbFnRaw_id_apply (D : DescentDatum B S hS Yi f)
    (p : (MemberSite B S hS Yi f hf)ᵒᵖ) (m : ↥(memberDatumObj B S hS Yi f hf D p)) :
    (memberDatumAbTransHom B S hS Yi f hf D p p (𝟙 p)).val.app
        (Opposite.op (chartSpaceIdChart B S hS (Yi p.unop.1) p.unop.2))
        (memberDatumAbRestrFn B S hS Yi f hf D p p (𝟙 p) m) = m :=
  Eq.trans (memberDatumAbFnRaw_eq_bundled B S hS Yi f hf D p p (𝟙 p) m)
    (memberDatumAbFn_id_apply B S hS Yi f hf D p m)

/-- The composition of two restriction maps of a descent datum has the values of the homomorphism
of `isAdditiveMap_memberDatumAbFn` for the composition. -/
theorem memberDatumAbFnRaw_comp_eq (D : DescentDatum B S hS Yi f)
    (p q r : (MemberSite B S hS Yi f hf)ᵒᵖ) (g : p ⟶ q) (h : q ⟶ r)
    (m : ↥(memberDatumObj B S hS Yi f hf D p)) :
    (memberDatumAbTransHom B S hS Yi f hf D q r h).val.app
        (Opposite.op (chartSpaceIdChart B S hS (Yi r.unop.1) r.unop.2))
        (memberDatumAbRestrFn B S hS Yi f hf D q r h
          ((memberDatumAbTransHom B S hS Yi f hf D p q g).val.app
            (Opposite.op (chartSpaceIdChart B S hS (Yi q.unop.1) q.unop.2))
            (memberDatumAbRestrFn B S hS Yi f hf D p q g m))) =
      (IsAdditiveMap.toAddMonoidHom
        (isAdditiveMap_memberDatumAbFn B S hS Yi f hf D p r (g ≫ h))).toZeroHom.toFun m :=
  Eq.trans (memberDatumAbFnRaw_eq_bundled B S hS Yi f hf D q r h _)
    (Eq.trans (addMonoidHomFun_congr _ _ _
        (memberDatumAbFnRaw_eq_bundled B S hS Yi f hf D p q g m))
      (memberDatumAbFn_comp_apply B S hS Yi f hf D p q r g h m))

/-- The restriction maps of a descent datum compose. -/
theorem memberDatumAbFnRaw_comp_apply (D : DescentDatum B S hS Yi f)
    (p q r : (MemberSite B S hS Yi f hf)ᵒᵖ) (g : p ⟶ q) (h : q ⟶ r)
    (m : ↥(memberDatumObj B S hS Yi f hf D p)) :
    (memberDatumAbTransHom B S hS Yi f hf D q r h).val.app
        (Opposite.op (chartSpaceIdChart B S hS (Yi r.unop.1) r.unop.2))
        (memberDatumAbRestrFn B S hS Yi f hf D q r h
          ((memberDatumAbTransHom B S hS Yi f hf D p q g).val.app
            (Opposite.op (chartSpaceIdChart B S hS (Yi q.unop.1) q.unop.2))
            (memberDatumAbRestrFn B S hS Yi f hf D p q g m))) =
      (memberDatumAbTransHom B S hS Yi f hf D p r (g ≫ h)).val.app
        (Opposite.op (chartSpaceIdChart B S hS (Yi r.unop.1) r.unop.2))
        (memberDatumAbRestrFn B S hS Yi f hf D p r (g ≫ h) m) :=
  Eq.trans (memberDatumAbFnRaw_comp_eq B S hS Yi f hf D p q r g h m)
    (Eq.symm (memberDatumAbFnRaw_eq_bundled B S hS Yi f hf D p r (g ≫ h) m))

/-- The restriction maps of a descent datum compose, with a name for the first value. -/
theorem memberDatumAbFnRaw_comp_of_eq (D : DescentDatum B S hS Yi f)
    (p q r : (MemberSite B S hS Yi f hf)ᵒᵖ) (g : p ⟶ q) (h : q ⟶ r)
    (m : ↥(memberDatumObj B S hS Yi f hf D p)) (y : ↥(memberDatumObj B S hS Yi f hf D q))
    (hy : (memberDatumAbTransHom B S hS Yi f hf D p q g).val.app
        (Opposite.op (chartSpaceIdChart B S hS (Yi q.unop.1) q.unop.2))
        (memberDatumAbRestrFn B S hS Yi f hf D p q g m) = y) :
    (memberDatumAbTransHom B S hS Yi f hf D q r h).val.app
        (Opposite.op (chartSpaceIdChart B S hS (Yi r.unop.1) r.unop.2))
        (memberDatumAbRestrFn B S hS Yi f hf D q r h y) =
      (memberDatumAbTransHom B S hS Yi f hf D p r (g ≫ h)).val.app
        (Opposite.op (chartSpaceIdChart B S hS (Yi r.unop.1) r.unop.2))
        (memberDatumAbRestrFn B S hS Yi f hf D p r (g ≫ h) m) := by
  subst hy
  exact memberDatumAbFnRaw_comp_apply B S hS Yi f hf D p q r g h m

/-- The restriction maps of a descent datum are additive and functorial. -/
theorem isAdditiveFunctorial_memberDatumAb (D : DescentDatum B S hS Yi f) :
    IsAdditiveFunctorial B S hS Yi f hf (fun p ↦ ↥(memberDatumObj B S hS Yi f hf D p))
      (fun _ ↦ inferInstance)
      (fun p q g m ↦ (memberDatumAbTransHom B S hS Yi f hf D p q g).val.app
        (Opposite.op (chartSpaceIdChart B S hS (Yi q.unop.1) q.unop.2))
        (memberDatumAbRestrFn B S hS Yi f hf D p q g m)) where
  additive p q g := isAdditiveMap_memberDatumAbFn B S hS Yi f hf D p q g
  id_apply p m := memberDatumAbFnRaw_id_apply B S hS Yi f hf D p m
  comp_apply p q r g h m y hy := memberDatumAbFnRaw_comp_of_eq B S hS Yi f hf D p q r g h m y hy

/-- The restriction maps of the presheaf of a descent datum are restriction maps of the modules
followed by transition isomorphisms. -/
theorem memberDatumAbFunctor_map_apply (D : DescentDatum B S hS Yi f)
    (p q : (MemberSite B S hS Yi f hf)ᵒᵖ) (g : p ⟶ q)
    (m : ↥(memberDatumObj B S hS Yi f hf D p)) :
    (memberFunctorOfLaws B S hS Yi f hf
        (isAdditiveFunctorial_memberDatumAb B S hS Yi f hf D)).map g m =
      (memberDatumAbTransHom B S hS Yi f hf D p q g).val.app
        (Opposite.op (chartSpaceIdChart B S hS (Yi q.unop.1) q.unop.2))
        (memberDatumAbRestrFn B S hS Yi f hf D p q g m) :=
  memberFunctorOfLaws_map_apply B S hS Yi f hf
    (isAdditiveFunctorial_memberDatumAb B S hS Yi f hf D) p q g m

end CoverDense

end AlgebraicGeometry.Space.QuasiCoherentDescent

end
