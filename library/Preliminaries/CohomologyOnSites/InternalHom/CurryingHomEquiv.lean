/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/CurryingHomEquiv.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Preliminaries.MoreOnAlgebra.HomComplex.Currying
public import Preliminaries.CohomologyOnSites.InternalHom.Bifunctor
public import Preliminaries.CohomologyOnSites.InternalHom.CurryingNaturality
public import Preliminaries.CohomologyOnSites.InternalHom.GlobalHomNaturality
import Preliminaries.Tags.StacksAttribute

/-!
# The currying bijection for morphisms of complexes on a ringed site

Let `X` be a ringed site and let `A`, `B`, `D` be complexes of `O`-modules. The isomorphism
`SheafHom(A, SheafHom(B, D)) ≅ SheafHom(Tot(A ⊗ B), D)` gives on global sections a bijection
`(A ⟶ SheafHom(B, D)) ≃ (Tot(A ⊗ B) ⟶ D)`.

## Main definitions

* `AlgebraicGeometry.RingedSite.curryCochainEquiv`,
  `AlgebraicGeometry.RingedSite.curryCocycleEquiv`: currying of cochains and of cocycles.
* `AlgebraicGeometry.RingedSite.curryHomAddEquiv`, `AlgebraicGeometry.RingedSite.curryHomEquiv`:
  currying of morphisms of complexes.
* `AlgebraicGeometry.RingedSite.cochainEvaluation`: the evaluation `Tot(SheafHom(B, D) ⊗ B) ⟶ D`.

## Main results

* `AlgebraicGeometry.RingedSite.curryHomEquiv_val_app_tensorComplexSection`: the transpose of `f`
  takes `a ⊗ b` to `f(a)(b)`.
* `AlgebraicGeometry.RingedSite.tensorComplexSection_hom_ext`: morphisms out of `Tot(A ⊗ B)` which
  agree on the sections `a ⊗ b` are equal.
* `AlgebraicGeometry.RingedSite.curryHomEquiv_naturality`: the bijection is natural in the three
  complexes.
* `AlgebraicGeometry.RingedSite.curryHomEquiv_eq_tensor_evaluation`: the transpose of `f` is `f ⊗ 1`
  followed by the evaluation.

## References

* [Stacks Project, Tag 0A90](https://stacks.math.columbia.edu/tag/0A90)
* [Stacks Project, Tag 0A8Z](https://stacks.math.columbia.edu/tag/0A8Z)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite CochainComplex.HomComplex
open DCAG.SheafOfModules.Tensor (ringSheaf tensorComplex)

namespace AlgebraicGeometry.RingedSite

universe u

attribute [local instance] ringSheafSectionsCommRing presheafOfModulesMonoidalCategory
  ringSheafOverSectionsCommRing

/-- The composition of `eⁿ` with the inverse is the identity, on elements. -/
private lemma iso_f_inv_hom_apply {c : ComplexShape ℤ}
    {P Q : HomologicalComplex AddCommGrpCat.{u} c} (e : P ≅ Q) (n : ℤ) (y : Q.X n) :
    AddCommGrpCat.Hom.hom (e.hom.f n) (AddCommGrpCat.Hom.hom (e.inv.f n) y) = y :=
  ((HomologicalComplex.eval AddCommGrpCat c n).mapIso e).inv_hom_id_apply y

variable (X : RingedSite.{u, u, u}) [HasWeakSheafify X.J AddCommGrpCat.{u}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  (A B D : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)

/-- The isomorphism `Hom(A, SheafHom(B, D)) ≅ Hom(Tot(A ⊗ B), D)` of complexes of abelian groups, up
to a lift of universes: the global sections of the isomorphism for `SheafHom`. -/
def curryGlobalIso :
    (AddCommGrpCat.uliftFunctor.{u}.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (A.HomComplex (sheafHomComplex X B D).obj) ≅
      (AddCommGrpCat.uliftFunctor.{u}.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (CochainComplex.HomComplex
          (((tensorComplex X.O).obj A).obj B) D) :=
  (sheafHomComplex X A (sheafHomComplex X B D).obj).globalSectionsIso.symm ≪≫
    ((abelianGlobalSectionsFunctor X).mapHomologicalComplex (ComplexShape.up ℤ)).mapIso
      (((SheafOfModules.toSheaf (ringSheaf X.O)).mapHomologicalComplex
        (ComplexShape.up ℤ)).mapIso (sheafHomTensorCurryIso X A B D)) ≪≫
    (sheafHomComplex X (((tensorComplex X.O).obj A).obj B)
      D).globalSectionsIso

/-- The isomorphism on global sections is the one for `SheafHom` between the two descriptions of the
global sections. -/
theorem curryGlobalIso_hom :
    (curryGlobalIso X A B D).hom =
      (sheafHomComplex X A (sheafHomComplex X B D).obj).globalSectionsIso.inv ≫
        globalSectionsComplexMap X (sheafHomTensorCurryIso X A B D).hom ≫
          (sheafHomComplex X (((tensorComplex X.O).obj A).obj B)
            D).globalSectionsIso.hom :=
  rfl

/-- The cochains `A ⟶ SheafHom(B, D)` of degree `n` are the cochains `Tot(A ⊗ B) ⟶ D` of degree `n`.
-/
def curryCochainEquiv (n : ℤ) :
    Cochain A (sheafHomComplex X B D).obj n ≃+
      Cochain (((tensorComplex X.O).obj A).obj B) D n :=
  AddEquiv.ulift.symm.trans
    ((((HomologicalComplex.eval AddCommGrpCat.{u} (ComplexShape.up ℤ) n).mapIso
      (curryGlobalIso X A B D)).addCommGroupIsoToAddEquiv).trans AddEquiv.ulift)

/-- Currying of cochains commutes with the differentials. -/
theorem curryCochainEquiv_delta (n : ℤ) (z : Cochain A (sheafHomComplex X B D).obj n) :
    δ n (n + 1) (curryCochainEquiv X A B D n z) =
      curryCochainEquiv X A B D (n + 1) (δ n (n + 1) z) := by
  have h := ConcreteCategory.congr_hom ((curryGlobalIso X A B D).hom.comm n (n + 1))
    (ULift.up z)
  exact congrArg ULift.down h

/-- The cocycles `A ⟶ SheafHom(B, D)` of degree `n` are the cocycles `Tot(A ⊗ B) ⟶ D` of degree `n`.
-/
def curryCocycleEquiv (n : ℤ) :
    Cocycle A (sheafHomComplex X B D).obj n ≃+
      Cocycle (((tensorComplex X.O).obj A).obj B) D n where
  toFun z := Cocycle.mk (curryCochainEquiv X A B D n z) (n + 1) rfl (by
    rw [curryCochainEquiv_delta, Cocycle.δ_eq_zero z (n + 1), map_zero])
  invFun w := Cocycle.mk ((curryCochainEquiv X A B D n).symm w) (n + 1) rfl (by
    apply (curryCochainEquiv X A B D (n + 1)).injective
    rw [← curryCochainEquiv_delta, AddEquiv.apply_symm_apply, Cocycle.δ_eq_zero w (n + 1),
      map_zero])
  left_inv z := Cocycle.ext (by
    simp only [Cocycle.mk_coe]
    exact (curryCochainEquiv X A B D n).symm_apply_apply _)
  right_inv w := Cocycle.ext (by
    simp only [Cocycle.mk_coe]
    exact (curryCochainEquiv X A B D n).apply_symm_apply _)
  map_add' z w := Cocycle.ext (by
    simp only [Cocycle.mk_coe, Cocycle.coe_add]
    exact map_add _ _ _)

/-- The isomorphism `(A ⟶ SheafHom(B, D)) ≃+ (Tot(A ⊗ B) ⟶ D)` of abelian groups. -/
def curryHomAddEquiv :
    (A ⟶ (sheafHomComplex X B D).obj) ≃+
      ((((tensorComplex X.O).obj A).obj B) ⟶ D) :=
  (Cocycle.equivHom A (sheafHomComplex X B D).obj).trans
    ((curryCocycleEquiv X A B D 0).trans
      (Cocycle.equivHom (((tensorComplex X.O).obj A).obj B) D).symm)

/-- The bijection `(A ⟶ SheafHom(B, D)) ≃ (Tot(A ⊗ B) ⟶ D)`. -/
def curryHomEquiv :
    (A ⟶ (sheafHomComplex X B D).obj) ≃
      ((((tensorComplex X.O).obj A).obj B) ⟶ D) :=
  (curryHomAddEquiv X A B D).toEquiv

/-- The transpose of a morphism in degree `i`, by currying of cochains of degree zero. -/
theorem curryHomEquiv_f (f : A ⟶ (sheafHomComplex X B D).obj) (i : ℤ) :
    (curryHomEquiv X A B D f).f i =
      (curryCochainEquiv X A B D 0 (Cochain.ofHom f)).v i i (add_zero i) :=
  rfl

/-- The bijection `(A ⟶ SheafHom(B, D)) ≃ (Tot(A ⊗ B) ⟶ D)`, with `SheafHom` as a bifunctor and the
tensor product as a functor on pairs. -/
def curryHomEquivPair :
    (A ⟶ ((sheafHomComplexBifunctor X).obj (op B)).obj D) ≃
      ((Functor.uncurry.obj (tensorComplex X.O)).obj (A, B) ⟶ D) :=
  curryHomEquiv X A B D

/-- The evaluation `Tot(SheafHom(B, D) ⊗ B) ⟶ D`: the transpose of the identity. -/
def cochainEvaluation :
    (((tensorComplex X.O).obj (sheafHomComplex X B D).obj).obj B) ⟶
      D :=
  curryHomEquiv X (sheafHomComplex X B D).obj B D (𝟙 _)

/-- The transpose of the evaluation is the identity of `SheafHom(B, D)`. -/
theorem curryHomEquiv_symm_cochainEvaluation :
    (curryHomEquiv X (sheafHomComplex X B D).obj B D).symm (cochainEvaluation X B D) =
      𝟙 (sheafHomComplex X B D).obj :=
  (curryHomEquiv X (sheafHomComplex X B D).obj B D).symm_apply_apply _

/-! ### Values on local sections -/

/-- The value on `a ⊗ b` of the cochain of the curried global section `s` is `z(a)(b)`, when `z` is
the cochain of `s`. -/
private lemma curry_v_app_tensorComplexSection_of_globalSection (n : ℤ)
    (z : Cochain A (sheafHomComplex X B D).obj n)
    (s : (globalSectionsComplex X (sheafHomComplex X A (sheafHomComplex X B D).obj).obj).X n)
    (hsz : AddCommGrpCat.Hom.hom
        ((sheafHomComplex X A (sheafHomComplex X B D).obj).globalSectionsIso.hom.f n) s =
      ULift.up z)
    (c d t r q : ℤ) (hcd : c + n = d) (htr : t + r = c) (htq : t + n = q) (hrq : r + q = d)
    (W : X.C) (a : (A.X t).val.obj (op W)) (l : (B.X r).val.obj (op W)) :
    ((AddCommGrpCat.Hom.hom
          ((sheafHomComplex X (((tensorComplex X.O).obj A).obj B)
            D).globalSectionsIso.hom.f n)
          (AddCommGrpCat.Hom.hom
            ((globalSectionsComplexMap X (sheafHomTensorCurryIso X A B D).hom).f n)
            s)).down.v c d hcd).val.app (op W) (tensorComplexSection X t r c htr a l) =
      applyHomSection X (sheafHomComplex X B D) W q r d hrq
        ((z.v t q htq).val.app (op W) a) l := by
  have hz : applyHomSection X (sheafHomComplex X A (sheafHomComplex X B D).obj) W n t q htq
        (s.val (op W)) a =
      ((z.v t q htq).val.app (op W)) a := by
    refine (sheafHomComplex_globalSectionsIso_v_app X A (sheafHomComplex X B D).obj n t q htq
      s W a).symm.trans ?_
    rw [hsz]
  rw [sheafHomComplex_globalSectionsIso_v_app, globalSectionsComplexMap_val]
  change applyHomSectionOver X
      (sheafHomComplex X (((tensorComplex X.O).obj A).obj B) D) W W
        (𝟙 W) n c d hcd
      (curryFun X W (s.val (op W))) (tensorComplexSection X t r c htr a l) = _
  rw [applyHomSectionOver_curryFun X W (s.val (op W)) c d hcd t r htr (𝟙 W) a l,
    ← curryRule_degree X W (s.val (op W)) t r d q htq hrq (𝟙 W) a l]
  exact congrArg (fun y ↦ applyHomSection X (sheafHomComplex X B D) W q r d hrq y l) hz

/-- Currying takes a cochain `z` to the cochain with `a ⊗ b ↦ z(a)(b)`. -/
theorem curryCochainEquiv_v_app_tensorComplexSection (n : ℤ)
    (z : Cochain A (sheafHomComplex X B D).obj n)
    (c d t r q : ℤ) (hcd : c + n = d) (htr : t + r = c) (htq : t + n = q) (hrq : r + q = d)
    (W : X.C) (a : (A.X t).val.obj (op W)) (l : (B.X r).val.obj (op W)) :
    ((curryCochainEquiv X A B D n z).v c d hcd).val.app (op W)
        (tensorComplexSection X t r c htr a l) =
      applyHomSection X (sheafHomComplex X B D) W q r d hrq
        ((z.v t q htq).val.app (op W) a) l :=
  curry_v_app_tensorComplexSection_of_globalSection X A B D n z _
    (iso_f_inv_hom_apply (sheafHomComplex X A (sheafHomComplex X B D).obj).globalSectionsIso n
      (ULift.up z))
    c d t r q hcd htr htq hrq W a l

/-- The transpose of `f : A ⟶ SheafHom(B, D)` takes `a ⊗ b` to `f(a)(b)`. -/
theorem curryHomEquiv_val_app_tensorComplexSection (f : A ⟶ (sheafHomComplex X B D).obj)
    (c t r : ℤ) (htr : t + r = c) (hrt : r + t = c) (W : X.C)
    (a : (A.X t).val.obj (op W)) (l : (B.X r).val.obj (op W)) :
    ((curryHomEquiv X A B D f).f c).val.app (op W)
        (tensorComplexSection X t r c htr a l) =
      applyHomSection X (sheafHomComplex X B D) W t r c hrt ((f.f t).val.app (op W) a) l := by
  rw [curryHomEquiv_f, curryCochainEquiv_v_app_tensorComplexSection X A B D 0 (Cochain.ofHom f)
    c c t r t (add_zero c) htr (add_zero t) hrt W a l, Cochain.ofHom_v]

/-- The evaluation takes `ξ ⊗ b` to `ξ(b)`, without a sign. -/
theorem cochainEvaluation_val_app_tensorComplexSection
    (c t r : ℤ) (htr : t + r = c) (hrt : r + t = c) (W : X.C)
    (ξ : ((sheafHomComplex X B D).obj.X t).val.obj (op W))
    (l : (B.X r).val.obj (op W)) :
    ((cochainEvaluation X B D).f c).val.app (op W)
        (tensorComplexSection X t r c htr ξ l) =
      applyHomSection X (sheafHomComplex X B D) W t r c hrt ξ l := by
  rw [cochainEvaluation, curryHomEquiv_val_app_tensorComplexSection X
    (sheafHomComplex X B D).obj B D (𝟙 _) c t r htr hrt W ξ l, HomologicalComplex.id_f]
  rfl

/-- Morphisms out of `Tot(A ⊗ B)` which agree on the sections `a ⊗ b` are equal. -/
theorem tensorComplexSection_hom_ext
    {e e' : (((tensorComplex X.O).obj A).obj B) ⟶ D}
    (h : ∀ (c t r : ℤ) (htr : t + r = c) (W : X.C)
      (a : (A.X t).val.obj (op W)) (l : (B.X r).val.obj (op W)),
      (e.f c).val.app (op W) (tensorComplexSection X t r c htr a l) =
        (e'.f c).val.app (op W) (tensorComplexSection X t r c htr a l)) :
    e = e' := by
  obtain ⟨g, rfl⟩ := (curryHomEquiv X A B D).surjective e
  obtain ⟨g', rfl⟩ := (curryHomEquiv X A B D).surjective e'
  refine congrArg (fun y ↦ curryHomEquiv X A B D y)
    (HomologicalComplex.hom_ext _ _ fun t ↦ SheafOfModules.hom_ext (PresheafOfModules.hom_ext
      fun W ↦ ModuleCat.hom_ext (LinearMap.ext fun a ↦ ?_)))
  obtain ⟨W⟩ := W
  refine homSection_ext X (sheafHomComplex X B D) W t fun r q hrq V i l ↦ ?_
  rw [applyHomSectionOver_restrict, applyHomSectionOver_restrict,
    ← PresheafOfModules.naturality_apply (g.f t).val i.op a,
    ← PresheafOfModules.naturality_apply (g'.f t).val i.op a,
    ← curryHomEquiv_val_app_tensorComplexSection X A B D g q t r (by lia) hrq V
      ((A.X t).val.map i.op a) l,
    ← curryHomEquiv_val_app_tensorComplexSection X A B D g' q t r (by lia) hrq V
      ((A.X t).val.map i.op a) l]
  exact h q t r (by lia) V ((A.X t).val.map i.op a) l

/-! ### Naturality -/

section Naturality

variable {A A' B B' D D' : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ}

/-- The currying bijection is natural in the three complexes: the transpose of
`u ≫ f ≫ SheafHom(φ, v)` is `u ⊗ φ` followed by the transpose of `f` and by `v`. -/
theorem curryHomEquiv_naturality (u : A' ⟶ A) (φ : B' ⟶ B) (v : D ⟶ D')
    (f : A ⟶ (sheafHomComplex X B D).obj) :
    curryHomEquiv X A' B' D' (u ≫ f ≫ homMap X φ v) =
      (((tensorComplex X.O).map u).app B' ≫ ((tensorComplex X.O).obj A).map φ) ≫
        curryHomEquiv X A B D f ≫ v := by
  refine tensorComplexSection_hom_ext X A' B' D' fun c t r htr W a l ↦ ?_
  have hrt : r + t = c := by lia
  rw [curryHomEquiv_val_app_tensorComplexSection X A' B' D' _ c t r htr hrt W a l]
  simp only [HomologicalComplex.comp_f _ (curryHomEquiv X A B D f ≫ v),
    HomologicalComplex.comp_f (curryHomEquiv X A B D f), HomologicalComplex.comp_f u,
    HomologicalComplex.comp_f f, comp_val_app_apply]
  rw [tensorComplexMap_tensorComplexSection,
    curryHomEquiv_val_app_tensorComplexSection X A B D f c t r htr hrt, applyHomSection_homMap]

/-- The transpose of `u ≫ f` is `u ⊗ 1` followed by the transpose of `f`. -/
theorem curryHomEquiv_naturality_source (u : A' ⟶ A)
    (B D : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)
    (f : A ⟶ (sheafHomComplex X B D).obj) :
    curryHomEquiv X A' B D (u ≫ f) =
      ((tensorComplex X.O).map u).app B ≫ curryHomEquiv X A B D f := by
  simpa [homMap_id] using curryHomEquiv_naturality X u (𝟙 B) (𝟙 D) f

/-- The transpose of `f ≫ SheafHom(1, v)` is the transpose of `f` followed by `v`. -/
theorem curryHomEquiv_naturality_target
    (A B : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ) (v : D ⟶ D')
    (f : A ⟶ (sheafHomComplex X B D).obj) :
    curryHomEquiv X A B D' (f ≫ homMap X (𝟙 B) v) = curryHomEquiv X A B D f ≫ v := by
  simpa using curryHomEquiv_naturality X (𝟙 A) (𝟙 B) v f

/-- The transpose of `f ≫ SheafHom(φ, 1)` is `1 ⊗ φ` followed by the transpose of `f`. -/
theorem curryHomEquiv_dinaturality
    (A D : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ) (φ : B' ⟶ B)
    (f : A ⟶ (sheafHomComplex X B D).obj) :
    curryHomEquiv X A B' D (f ≫ homMap X φ (𝟙 D)) =
      ((tensorComplex X.O).obj A).map φ ≫ curryHomEquiv X A B D f := by
  simpa using curryHomEquiv_naturality X (𝟙 A) φ (𝟙 D) f

/-- The transpose of `f` is `f ⊗ 1` followed by the evaluation. -/
theorem curryHomEquiv_eq_tensor_evaluation
    (A B D : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)
    (f : A ⟶ (sheafHomComplex X B D).obj) :
    curryHomEquiv X A B D f = ((tensorComplex X.O).map f).app B ≫ cochainEvaluation X B D := by
  simpa [cochainEvaluation] using
    curryHomEquiv_naturality_source X f B D (𝟙 (sheafHomComplex X B D).obj)

/-- The transpose of `SheafHom(φ, 1) : SheafHom(B, D) ⟶ SheafHom(B', D)` is `1 ⊗ φ` followed by the
evaluation. -/
theorem curryHomEquiv_homMap (B B' D : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)
    (φ : B' ⟶ B) :
    curryHomEquiv X (sheafHomComplex X B D).obj B' D (homMap X φ (𝟙 D)) =
      ((tensorComplex X.O).obj (sheafHomComplex X B D).obj).map φ ≫ cochainEvaluation X B D := by
  simpa [cochainEvaluation] using curryHomEquiv_dinaturality X _ D φ (𝟙 (sheafHomComplex X B D).obj)

end Naturality

end AlgebraicGeometry.RingedSite

end
