/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjQcohSheaf/PowerTransitionColimit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.PowerTransitionDescent

/-!
# Equivalent quadruples have the same transitions

Let `𝒜` be a graded algebra on a scheme `S` and `T` a scheme over `S`.  If two quadruples of
degrees `d` and `d'` are compatible at `(a, a')`, where `a d = a' d'`, their transitions to this
degree are strictly equivalent.  In particular, equivalent quadruples have the same class in
`F_{d d'}(T)`.

## Main definitions

* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.Quadruple.congrDegree` and
  `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.Fd.congrDegree`: a quadruple, and a class, read in
  an equal degree.
* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.scalePairIso`: the isomorphism of the Laurent
  algebras of `L^{⊗ a}` and `(L')^{⊗ a'}` given by the compatibility.

## Main results

* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.Quadruple.strictlyEquivalent_scale_of_compatibleAt`:
  the statement for quadruples.
* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.Fd.scale_eq_of_equivalent`: the statement for
  classes.

## References

* [Stacks Project, Tag 01NS](https://stacks.math.columbia.edu/tag/01NS)
* [Stacks Project, Tag 01NN](https://stacks.math.columbia.edu/tag/01NN)
* [Stacks Project, Tag 01NW](https://stacks.math.columbia.edu/tag/01NW)
* [Stacks Project, Tag 01NX](https://stacks.math.columbia.edu/tag/01NX)
* [Stacks Project, Tag 01NY](https://stacks.math.columbia.edu/tag/01NY)
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory

open AlgebraicGeometry DCAG.RingedSpace DCAG.PullbackTensorCoherence
open DCAG.SheafOfModules.TensorPower

attribute [local instance] DCAG.PullbackGradedAlgebra.monoidalCategory

universe u

namespace DCAG.AlgebraicGeometry.RelativeProjQcohSheaf

open DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.LaurentPullback

attribute [local instance] isInvertible_piece

variable {T S : Scheme.{u}} {f : T ⟶ S}
  {A : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf S.toRingedSpace)} {d d' : ℤ}

namespace Twisting

variable {L : SheafOfModules.{u} (structureRingSheaf T.toRingedSpace)}
  [DCAG.SheafOfModules.IsInvertible T.toRingedSpace.presheaf (isSheafStruct T) L]

/-- The graded map `ψ` of degree `d`, as one of degree `e`, for `d = e`. -/
def congrDegree (ψ : Twisting f A d L) {e : ℤ} (h : d = e) : Twisting f A e L where
  app i := (pullbackFunctor (ringedSpaceHom f)).map
      (eqToHom (congrArg A.piece (show i * e = i * d by rw [h]))) ≫ ψ.app i
  app_mul i j := by
    subst h
    simpa using ψ.app_mul i j
  app_one := by
    subst h
    simpa using ψ.app_one

/-- The components of `ψ` read in an equal degree. -/
@[simp] theorem congrDegree_app (ψ : Twisting f A d L) {e : ℤ} (h : d = e) (i : ℤ) :
    (ψ.congrDegree h).app i =
      (pullbackFunctor (ringedSpaceHom f)).map
          (eqToHom (congrArg A.piece (show i * e = i * d by rw [h]))) ≫ ψ.app i :=
  rfl

end Twisting

namespace Quadruple

/-- A quadruple of degree `d`, as one of degree `e`, for `d = e`. -/
def congrDegree (P : Quadruple f A d) {e : ℤ} (h : d = e) : Quadruple f A e where
  L := P.L
  isInvertible := P.isInvertible
  twisting := P.twisting.congrDegree h
  epi_app_one := by
    subst h
    have := P.epi_app_one
    change Epi ((pullbackFunctor (ringedSpaceHom f)).map
      (eqToHom (congrArg A.piece (show 1 * d = 1 * d from rfl))) ≫ P.twisting.app 1)
    infer_instance

/-- The invertible module of a quadruple read in an equal degree is the same. -/
@[simp] theorem congrDegree_L (P : Quadruple f A d) {e : ℤ} (h : d = e) :
    (P.congrDegree h).L = P.L :=
  rfl

/-- The components of the graded map of a quadruple read in an equal degree. -/
@[simp] theorem congrDegree_twisting_app (P : Quadruple f A d) {e : ℤ} (h : d = e) (i : ℤ) :
    (P.congrDegree h).twisting.app i =
      (pullbackFunctor (ringedSpaceHom f)).map
          (eqToHom (congrArg A.piece (show i * e = i * d by rw [h]))) ≫ P.twisting.app i :=
  rfl

/-- Strictly equivalent quadruples are so when read in an equal degree. -/
theorem StrictlyEquivalent.congrDegree {P Q : Quadruple f A d} (hPQ : StrictlyEquivalent P Q)
    {e : ℤ} (h : d = e) :
    StrictlyEquivalent (P.congrDegree h) (Q.congrDegree h) := by
  subst h
  obtain ⟨β, γ, h1, hψ⟩ := hPQ
  refine ⟨β, γ, h1, fun n ↦ ?_⟩
  exact (Category.assoc _ _ _).trans (congrArg
    (fun z ↦ (pullbackFunctor (ringedSpaceHom f)).map
      (eqToHom (congrArg A.piece (show n * d = n * d from rfl))) ≫ z) (hψ n))

end Quadruple

/-- The bijection `F_d(T) → F_e(T)` for `d = e`. -/
def Fd.congrDegree {A : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf S.toRingedSpace)}
    {d e : ℤ} (h : d = e) (ξ : Fd A d T) : Fd A e T :=
  ⟨ξ.1,
    Quotient.map (sa := Quadruple.setoid ξ.1 A d) (sb := Quadruple.setoid ξ.1 A e)
      (fun P ↦ P.congrDegree h) (fun _ _ hPQ ↦ hPQ.congrDegree h) ξ.2⟩

/-- The map `Fd.congrDegree h` sends the class of `P` to that of `P.congrDegree h`. -/
@[simp] theorem Fd.congrDegree_mk
    {A : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf S.toRingedSpace)} {d e : ℤ}
    (h : d = e) (f : T ⟶ S) (P : Quadruple f A d) :
    Fd.congrDegree h (Fd.mk f P) = Fd.mk f (P.congrDegree h) :=
  rfl

/-- If isomorphisms carry a multiplication `m` to `m'`, their inverses carry `m'` to `m`. -/
private theorem inv_mul_square {C : Type*} [Category C] [MonoidalCategory C]
    {A₁ A₂ A₃ B₁ B₂ B₃ : C} (e₁ : A₁ ≅ B₁) (e₂ : A₂ ≅ B₂) (e₃ : A₃ ≅ B₃)
    (m : A₁ ⊗ A₂ ⟶ A₃) (m' : B₁ ⊗ B₂ ⟶ B₃)
    (h : m ≫ e₃.hom = (e₁.hom ⊗ₘ e₂.hom) ≫ m') :
    m' ≫ e₃.inv = (e₁.inv ⊗ₘ e₂.inv) ≫ m := by
  have hee : (e₁.inv ⊗ₘ e₂.inv) ≫ (e₁.hom ⊗ₘ e₂.hom) = CategoryStruct.id (B₁ ⊗ B₂) :=
    (MonoidalCategory.tensorIso e₁ e₂).inv_hom_id
  rw [← Category.id_comp (m' ≫ e₃.inv), ← hee, Category.assoc,
    ← Category.assoc (e₁.hom ⊗ₘ e₂.hom), ← h, Category.assoc, e₃.hom_inv_id, Category.comp_id]

section ScalePair

variable {L L' : SheafOfModules.{u} (structureRingSheaf T.toRingedSpace)}
  [DCAG.SheafOfModules.IsInvertible T.toRingedSpace.presheaf (isSheafStruct T) L]
  [DCAG.SheafOfModules.IsInvertible T.toRingedSpace.presheaf (isSheafStruct T) L']
  {a a' : ℤ}

/-- The families of isomorphisms `L^{⊗ p} ≅ (L')^{⊗ q}`, for all multiples `(p, q)` of `(a, a')`. -/
abbrev ScaledFamily (L L' : SheafOfModules.{u} (structureRingSheaf T.toRingedSpace))
    [DCAG.SheafOfModules.IsInvertible T.toRingedSpace.presheaf (isSheafStruct T) L]
    [DCAG.SheafOfModules.IsInvertible T.toRingedSpace.presheaf (isSheafStruct T) L']
    (a a' : ℤ) :=
  ∀ p q : ℤ, Quadruple.IsScaledPair a a' p q → ((laurent L).piece p ≅ (laurent L').piece q)

/-- The isomorphisms of a family are multiplicative. -/
abbrev IsMulScaledFamily (γ : ScaledFamily L L' a a') : Prop :=
  ∀ (p q p' q' : ℤ) (h : Quadruple.IsScaledPair a a' p q)
      (h' : Quadruple.IsScaledPair a a' p' q'),
    MonoidalCategoryStruct.tensorHom (γ p q h).hom (γ p' q' h').hom ≫
        (laurent L').mulSheaf q q' =
      (laurent L).mulSheaf p p' ≫ (γ (p + p') (q + q') (h.add h')).hom

/-- The isomorphism of a family at `(i a, i a')`. -/
abbrev familyAt (γ : ScaledFamily L L' a a') (i : ℤ) :
    (laurent L).piece (i * a) ≅ (laurent L').piece (i * a') :=
  γ (i * a) (i * a') ⟨i, rfl, rfl⟩

/-- The isomorphisms of a family are compatible with those given by equal degrees. -/
theorem familyAt_reindex (γ : ScaledFamily L L' a a') {p q p₁ q₁ : ℤ} (hp : p = p₁)
    (hq : q = q₁) (h : Quadruple.IsScaledPair a a' p q)
    (h₁ : Quadruple.IsScaledPair a a' p₁ q₁) :
    (reindexIso L hp).hom ≫ (γ p₁ q₁ h₁).hom = (γ p q h).hom ≫ (reindexIso L' hq).hom := by
  subst hp
  subst hq
  change CategoryStruct.id _ ≫ _ = _ ≫ CategoryStruct.id _
  rw [Category.id_comp, Category.comp_id]

/-- The isomorphisms of a multiplicative family are compatible with the multiplications
`mulPairIso`. -/
theorem mulPairIso_familyAt (γ : ScaledFamily L L' a a') (hmul : IsMulScaledFamily γ)
    (i j : ℤ) :
    (mulPairIso L (degMul (rfl : i + j = i + j) a)).hom ≫ (familyAt γ (i + j)).hom =
      ((familyAt γ i).hom ⊗ₘ (familyAt γ j).hom) ≫
        (mulPairIso L' (degMul (rfl : i + j = i + j) a')).hom := by
  have hγ := hmul (i * a) (i * a') (j * a) (j * a') ⟨i, rfl, rfl⟩ ⟨j, rfl, rfl⟩
  rw [mulSheaf_laurent, mulSheaf_laurent] at hγ
  have hre := familyAt_reindex γ (degMul (rfl : i + j = i + j) a)
    (degMul (rfl : i + j = i + j) a')
    (show Quadruple.IsScaledPair a a' (i * a + j * a) (i * a' + j * a') from
      ⟨i + j, by ring, by ring⟩)
    ⟨i + j, rfl, rfl⟩
  change ((mulIso L (i * a) (j * a)).hom ≫
      (reindexIso L (degMul (rfl : i + j = i + j) a)).hom) ≫ (familyAt γ (i + j)).hom =
    ((familyAt γ i).hom ⊗ₘ (familyAt γ j).hom) ≫ ((mulIso L' (i * a') (j * a')).hom ≫
      (reindexIso L' (degMul (rfl : i + j = i + j) a')).hom)
  rw [Category.assoc, hre]
  have hγ' := congrArg
    (fun z ↦ z ≫ (reindexIso L' (degMul (rfl : i + j = i + j) a')).hom) hγ
  simp only [Category.assoc] at hγ' ⊢
  exact hγ'.symm

/-- The morphism `(L^{⊗ a})^{⊗ i} ⟶ ((L')^{⊗ a'})^{⊗ i}` given by a family. -/
def scalePairApp (γ : ScaledFamily L L' a a') (i : ℤ) :
    (laurent (powModule L a)).piece i ⟶ (laurent (powModule L' a')).piece i :=
  (powPowIso L a i).inv ≫ (familyAt γ i).hom ≫ (powPowIso L' a' i).hom

/-- The morphism `((L')^{⊗ a'})^{⊗ i} ⟶ (L^{⊗ a})^{⊗ i}` given by the inverses of a family. -/
def scalePairInvApp (γ : ScaledFamily L L' a a') (i : ℤ) :
    (laurent (powModule L' a')).piece i ⟶ (laurent (powModule L a)).piece i :=
  (powPowIso L' a' i).inv ≫ (familyAt γ i).inv ≫ (powPowIso L a i).hom

/-- The morphisms `scalePairApp` of a multiplicative family are multiplicative. -/
theorem scalePairApp_mulSheaf (γ : ScaledFamily L L' a a') (hmul : IsMulScaledFamily γ)
    (i j : ℤ) :
    SheafOfModules.GradedAlgebra.mulSheaf (laurent (powModule L a)) i j ≫
        scalePairApp γ (i + j) =
      (scalePairApp γ i ⊗ₘ scalePairApp γ j) ≫
        SheafOfModules.GradedAlgebra.mulSheaf (laurent (powModule L' a')) i j :=
  conj_mul_square (powPowIso L a i) (powPowIso L a j) (powPowIso L a (i + j))
    (powPowIso L' a' i) (powPowIso L' a' j) (powPowIso L' a' (i + j)) _ _ _ _
    (familyAt γ i).hom (familyAt γ j).hom (familyAt γ (i + j)).hom
    (powPowIso_mul L a i j) (powPowIso_mul L' a' i j) (mulPairIso_familyAt γ hmul i j)

/-- The morphisms `scalePairInvApp` of a multiplicative family are multiplicative. -/
theorem scalePairInvApp_mulSheaf (γ : ScaledFamily L L' a a') (hmul : IsMulScaledFamily γ)
    (i j : ℤ) :
    SheafOfModules.GradedAlgebra.mulSheaf (laurent (powModule L' a')) i j ≫
        scalePairInvApp γ (i + j) =
      (scalePairInvApp γ i ⊗ₘ scalePairInvApp γ j) ≫
        SheafOfModules.GradedAlgebra.mulSheaf (laurent (powModule L a)) i j :=
  conj_mul_square (powPowIso L' a' i) (powPowIso L' a' j) (powPowIso L' a' (i + j))
    (powPowIso L a i) (powPowIso L a j) (powPowIso L a (i + j)) _ _ _ _
    (familyAt γ i).inv (familyAt γ j).inv (familyAt γ (i + j)).inv
    (powPowIso_mul L' a' i j) (powPowIso_mul L a i j)
    (inv_mul_square (familyAt γ i) (familyAt γ j) (familyAt γ (i + j)) _ _
      (mulPairIso_familyAt γ hmul i j))

/-- The isomorphism of the Laurent algebras of `L^{⊗ a}` and `(L')^{⊗ a'}` given by a multiplicative
family. -/
def scalePairIso (γ : ScaledFamily L L' a a') (hmul : IsMulScaledFamily γ) :
    laurent (powModule L a) ≅ laurent (powModule L' a') where
  hom := homOfMulSheaf _ _ (scalePairApp γ) (scalePairApp_mulSheaf γ hmul)
  inv := homOfMulSheaf _ _ (scalePairInvApp γ) (scalePairInvApp_mulSheaf γ hmul)
  hom_inv_id := SheafOfModules.GradedAlgebra.Hom.ext fun i ↦ by
    change scalePairApp γ i ≫ scalePairInvApp γ i =
      CategoryStruct.id ((laurent (powModule L a)).piece i)
    simp only [scalePairApp, scalePairInvApp, Category.assoc, Iso.hom_inv_id_assoc,
      Iso.inv_hom_id]
  inv_hom_id := SheafOfModules.GradedAlgebra.Hom.ext fun i ↦ by
    change scalePairInvApp γ i ≫ scalePairApp γ i =
      CategoryStruct.id ((laurent (powModule L' a')).piece i)
    simp only [scalePairApp, scalePairInvApp, Category.assoc, Iso.hom_inv_id_assoc,
      Iso.inv_hom_id_assoc, Iso.inv_hom_id]

/-- The components of `scalePairIso γ hmul`. -/
@[simp] theorem scalePairIso_hom_app (γ : ScaledFamily L L' a a') (hmul : IsMulScaledFamily γ)
    (i : ℤ) : (scalePairIso γ hmul).hom.app i = scalePairApp γ i :=
  rfl

end ScalePair

namespace Quadruple

variable {P : Quadruple f A d} {Q : Quadruple f A d'}

/-- If two quadruples are compatible at `(a, a')`, their transitions to the degree `a d = a' d'` are
strictly equivalent. -/
theorem strictlyEquivalent_scale_of_compatibleAt {a a' : ℤ} (ha : 0 < a) (ha' : 0 < a')
    (h : CompatibleAt P Q a a') (hm : a' * d' = a * d) :
    StrictlyEquivalent (P.scale ha) ((Q.scale ha').congrDegree hm) := by
  obtain ⟨hm0, γ, hmul, _, hψ⟩ := h
  refine (strictlyEquivalent_iff_exists_hom _ _).mpr ⟨scalePairIso γ hmul, fun i ↦ ?_⟩
  change P.twisting.scaleApp a i ≫ scalePairApp γ i =
    (pullbackFunctor (ringedSpaceHom f)).map
        (eqToHom (congrArg A.piece (show i * (a * d) = i * (a' * d') by rw [hm]))) ≫
      Q.twisting.scaleApp a' i
  have hfam := hψ (i * a) (i * a') ⟨i, rfl, rfl⟩
  simp only [Twisting.scaleApp, scalePairApp, Category.assoc, Iso.hom_inv_id_assoc]
  rw [← Category.assoc (P.twisting.app (i * a)), hfam]
  simp [← Functor.map_comp_assoc]

/-- Equivalent quadruples of degrees `d` and `d'` have strictly equivalent transitions to the degree
`d d'`. -/
theorem strictlyEquivalent_scale_of_equivalent (hd : 0 < d) (hd' : 0 < d') (h : Equivalent P Q) :
    StrictlyEquivalent (P.scale hd') ((Q.scale hd).congrDegree (mul_comm d d')) :=
  strictlyEquivalent_scale_of_compatibleAt hd' hd h (mul_comm d d')

end Quadruple

/-- The classes of two equivalent quadruples of degrees `d` and `d'` have the same image in
`F_{d d'}(T)`. -/
theorem Fd.scale_eq_of_equivalent
    {A : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf S.toRingedSpace)} {d d' : ℤ}
    (hd : 0 < d) (hd' : 0 < d') {f : T ⟶ S} {P : Quadruple f A d} {Q : Quadruple f A d'}
    (h : Quadruple.Equivalent P Q) :
    Fd.scale hd' (Fd.mk f P) =
      Fd.congrDegree (mul_comm d d') (Fd.scale hd (Fd.mk f Q)) := by
  rw [Fd.scale_mk, Fd.scale_mk, Fd.congrDegree_mk]
  exact (Fd.mk_eq_mk_iff _ _).mpr
    (Quadruple.strictlyEquivalent_scale_of_equivalent hd hd' h)

end DCAG.AlgebraicGeometry.RelativeProjQcohSheaf
