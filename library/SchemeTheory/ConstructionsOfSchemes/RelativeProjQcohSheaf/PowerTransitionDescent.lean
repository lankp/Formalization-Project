/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjQcohSheaf/PowerTransitionDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.PowerTransition
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.UnionPullback

/-!
# The transitions of the classes of quadruples

Let `𝒜` be a graded algebra on a scheme `S` and `T` a scheme over `S`.  For `a > 0`, the
transition of quadruples from degree `d` to degree `a d` respects strict equivalence, and a
quadruple is equivalent to its transition.  Hence it gives a map `F_d(T) → F_{a d}(T)`, compatible
with the maps to the union `F(T)`.

## Main definitions

* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.scaleCongrIso`: the isomorphism of the Laurent
  algebras of `L^{⊗ a}` and `(L')^{⊗ a}` given by one of those of `L` and `L'`.
* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.Fd.scale`: the map `F_d(T) → F_{a d}(T)`.

## Main results

* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.Quadruple.StrictlyEquivalent.scale`: the transition
  respects strict equivalence.
* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.Quadruple.equivalent_scale`: a quadruple is
  equivalent to its transition.
* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.Fd.toF_scale`: the compatibility with the maps to
  `F(T)`.

## References

* [Stacks Project, Tag 01NS](https://stacks.math.columbia.edu/tag/01NS)
* [Stacks Project, Tag 01NN](https://stacks.math.columbia.edu/tag/01NN)
* [Stacks Project, Tag 01NY](https://stacks.math.columbia.edu/tag/01NY)
* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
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

/-- A multiplicative family of morphisms remains multiplicative after conjugation with
multiplicative isomorphisms, in an arbitrary monoidal category. -/
theorem conj_mul_square {C : Type*} [Category C] [MonoidalCategory C]
    {A₁ A₂ A₃ B₁ B₂ B₃ A₁' A₂' A₃' B₁' B₂' B₃' : C}
    (p₁ : A₁ ≅ B₁) (p₂ : A₂ ≅ B₂) (p₃ : A₃ ≅ B₃)
    (q₁ : A₁' ≅ B₁') (q₂ : A₂' ≅ B₂') (q₃ : A₃' ≅ B₃')
    (mA : A₁ ⊗ A₂ ⟶ A₃) (mB : B₁ ⊗ B₂ ⟶ B₃) (mA' : A₁' ⊗ A₂' ⟶ A₃') (mB' : B₁' ⊗ B₂' ⟶ B₃')
    (g₁ : A₁ ⟶ A₁') (g₂ : A₂ ⟶ A₂') (g₃ : A₃ ⟶ A₃')
    (hA : mA ≫ p₃.hom = (p₁.hom ⊗ₘ p₂.hom) ≫ mB)
    (hA' : mA' ≫ q₃.hom = (q₁.hom ⊗ₘ q₂.hom) ≫ mB')
    (key : mA ≫ g₃ = (g₁ ⊗ₘ g₂) ≫ mA') :
    mB ≫ p₃.inv ≫ g₃ ≫ q₃.hom =
      ((p₁.inv ≫ g₁ ≫ q₁.hom) ⊗ₘ (p₂.inv ≫ g₂ ≫ q₂.hom)) ≫ mB' := by
  have hpp : (p₁.inv ⊗ₘ p₂.inv) ≫ (p₁.hom ⊗ₘ p₂.hom) = CategoryStruct.id (B₁ ⊗ B₂) :=
    (MonoidalCategory.tensorIso p₁ p₂).inv_hom_id
  have h1 : mB ≫ p₃.inv = (p₁.inv ⊗ₘ p₂.inv) ≫ mA := by
    rw [← Category.id_comp (mB ≫ p₃.inv), ← hpp, Category.assoc,
      ← Category.assoc (p₁.hom ⊗ₘ p₂.hom), ← hA, Category.assoc, p₃.hom_inv_id, Category.comp_id]
  have e1 : mB ≫ p₃.inv ≫ g₃ ≫ q₃.hom = (p₁.inv ⊗ₘ p₂.inv) ≫ mA ≫ g₃ ≫ q₃.hom := by
    rw [← Category.assoc, h1, Category.assoc]
  have e2 : mA ≫ g₃ ≫ q₃.hom = (g₁ ⊗ₘ g₂) ≫ (q₁.hom ⊗ₘ q₂.hom) ≫ mB' := by
    rw [← Category.assoc, key, Category.assoc, hA']
  rw [e1, e2, ← Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom, ← Category.assoc,
    MonoidalCategory.tensorHom_comp_tensorHom]
  simp only [Category.assoc]

section ScaleCongr

variable {T : Scheme.{u}}
  {L L' : SheafOfModules.{u} (structureRingSheaf T.toRingedSpace)}
  [DCAG.SheafOfModules.IsInvertible T.toRingedSpace.presheaf (isSheafStruct T) L]
  [DCAG.SheafOfModules.IsInvertible T.toRingedSpace.presheaf (isSheafStruct T) L']

/-- The components of a homomorphism of Laurent algebras are compatible with the isomorphisms given
by equal degrees. -/
theorem laurentHom_app_reindex (γ : laurent L ⟶ laurent L') {n m : ℤ} (h : n = m) :
    (reindexIso L h).hom ≫ γ.app m = γ.app n ≫ (reindexIso L' h).hom := by
  subst h
  change CategoryStruct.id _ ≫ _ = _ ≫ CategoryStruct.id _
  rw [Category.id_comp, Category.comp_id]

/-- The components of a homomorphism of Laurent algebras are compatible with the multiplications
`mulPairIso`. -/
theorem mulPairIso_app (γ : laurent L ⟶ laurent L') (a i j : ℤ) :
    (mulPairIso L (degMul (rfl : i + j = i + j) a)).hom ≫ γ.app ((i + j) * a) =
      (γ.app (i * a) ⊗ₘ γ.app (j * a)) ≫
        (mulPairIso L' (degMul (rfl : i + j = i + j) a)).hom := by
  have hγ := mulSheaf_comp_app (laurent L) (laurent L') γ (i * a) (j * a)
  rw [mulSheaf_laurent, mulSheaf_laurent] at hγ
  change ((mulIso L (i * a) (j * a)).hom ≫
      (reindexIso L (degMul (rfl : i + j = i + j) a)).hom) ≫ γ.app ((i + j) * a) =
    (γ.app (i * a) ⊗ₘ γ.app (j * a)) ≫ ((mulIso L' (i * a) (j * a)).hom ≫
      (reindexIso L' (degMul (rfl : i + j = i + j) a)).hom)
  rw [Category.assoc, laurentHom_app_reindex γ (degMul (rfl : i + j = i + j) a),
    ← Category.assoc]
  exact Eq.trans
    (congrArg (fun z ↦ z ≫ (reindexIso L' (degMul (rfl : i + j = i + j) a)).hom) hγ)
    (Category.assoc _ _ _)

/-- The morphism `(L^{⊗ a})^{⊗ i} ⟶ ((L')^{⊗ a})^{⊗ i}` given by a homomorphism `γ` of the Laurent
algebras of `L` and `L'`. -/
def scaleCongrApp (γ : laurent L ⟶ laurent L') (a i : ℤ) :
    (laurent (powModule L a)).piece i ⟶ (laurent (powModule L' a)).piece i :=
  (powPowIso L a i).inv ≫ γ.app (i * a) ≫ (powPowIso L' a i).hom

/-- The isomorphism `L^{⊗ i a} ≅ (L^{⊗ a})^{⊗ i}` is natural in the Laurent algebra of `L`. -/
theorem powPowIso_scaleCongrApp (γ : laurent L ⟶ laurent L') (a i : ℤ) :
    (powPowIso L a i).hom ≫ scaleCongrApp γ a i =
      γ.app (i * a) ≫ (powPowIso L' a i).hom := by
  rw [scaleCongrApp]
  exact (powPowIso L a i).hom_inv_id_assoc _

/-- The morphisms `scaleCongrApp γ a i` are multiplicative. -/
theorem scaleCongrApp_mulSheaf (γ : laurent L ⟶ laurent L') (a i j : ℤ) :
    SheafOfModules.GradedAlgebra.mulSheaf (laurent (powModule L a)) i j ≫
        scaleCongrApp γ a (i + j) =
      (scaleCongrApp γ a i ⊗ₘ scaleCongrApp γ a j) ≫
        SheafOfModules.GradedAlgebra.mulSheaf (laurent (powModule L' a)) i j :=
  conj_mul_square (powPowIso L a i) (powPowIso L a j) (powPowIso L a (i + j))
    (powPowIso L' a i) (powPowIso L' a j) (powPowIso L' a (i + j)) _ _ _ _
    (γ.app (i * a)) (γ.app (j * a)) (γ.app ((i + j) * a))
    (powPowIso_mul L a i j) (powPowIso_mul L' a i j) (mulPairIso_app γ a i j)

/-- The morphisms `scaleCongrApp γ a i`, as a homomorphism of graded algebras. -/
def scaleCongrHom (γ : laurent L ⟶ laurent L') (a : ℤ) :
    laurent (powModule L a) ⟶ laurent (powModule L' a) :=
  homOfMulSheaf _ _ (scaleCongrApp γ a) (scaleCongrApp_mulSheaf γ a)

/-- The components of `scaleCongrHom γ a`. -/
@[simp] theorem scaleCongrHom_app (γ : laurent L ⟶ laurent L') (a i : ℤ) :
    (scaleCongrHom γ a).app i = scaleCongrApp γ a i := rfl

/-- The isomorphism of the Laurent algebras of `L^{⊗ a}` and `(L')^{⊗ a}` given by one of those of
`L` and `L'`. -/
def scaleCongrIso (γ : laurent L ≅ laurent L') (a : ℤ) :
    laurent (powModule L a) ≅ laurent (powModule L' a) where
  hom := scaleCongrHom γ.hom a
  inv := scaleCongrHom γ.inv a
  hom_inv_id := SheafOfModules.GradedAlgebra.Hom.ext fun i ↦ by
    have h : γ.hom.app (i * a) ≫ γ.inv.app (i * a) =
        CategoryStruct.id ((laurent L).piece (i * a)) :=
      congrArg (fun φ : laurent L ⟶ laurent L ↦ φ.app (i * a)) γ.hom_inv_id
    change scaleCongrApp γ.hom a i ≫ scaleCongrApp γ.inv a i =
      CategoryStruct.id ((laurent (powModule L a)).piece i)
    simp only [scaleCongrApp, Category.assoc, Iso.hom_inv_id_assoc]
    rw [← Category.assoc (γ.hom.app (i * a)), h, Category.id_comp, Iso.inv_hom_id]
  inv_hom_id := SheafOfModules.GradedAlgebra.Hom.ext fun i ↦ by
    have h : γ.inv.app (i * a) ≫ γ.hom.app (i * a) =
        CategoryStruct.id ((laurent L').piece (i * a)) :=
      congrArg (fun φ : laurent L' ⟶ laurent L' ↦ φ.app (i * a)) γ.inv_hom_id
    change scaleCongrApp γ.inv a i ≫ scaleCongrApp γ.hom a i =
      CategoryStruct.id ((laurent (powModule L' a)).piece i)
    simp only [scaleCongrApp, Category.assoc, Iso.hom_inv_id_assoc]
    rw [← Category.assoc (γ.inv.app (i * a)), h, Category.id_comp, Iso.inv_hom_id]

/-- The components of `scaleCongrIso γ a`. -/
@[simp] theorem scaleCongrIso_app (γ : laurent L ≅ laurent L') (a i : ℤ) :
    (scaleCongrIso γ a).hom.app i = scaleCongrApp γ.hom a i := rfl

end ScaleCongr

section Scale

variable {T S : Scheme.{u}} {f : T ⟶ S}
  {A : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf S.toRingedSpace)} {d : ℤ}
  {L L' : SheafOfModules.{u} (structureRingSheaf T.toRingedSpace)}
  [DCAG.SheafOfModules.IsInvertible T.toRingedSpace.presheaf (isSheafStruct T) L]
  [DCAG.SheafOfModules.IsInvertible T.toRingedSpace.presheaf (isSheafStruct T) L']

namespace Twisting

/-- If `γ` carries `ψ` to `ψ'`, then `scaleCongrApp γ a` carries the transition of `ψ` to that of
`ψ'`. -/
theorem scaleApp_comp_scaleCongrApp (ψ : Twisting f A d L) (ψ' : Twisting f A d L')
    (γ : laurent L ⟶ laurent L') (hγ : ∀ n : ℤ, ψ.app n ≫ γ.app n = ψ'.app n) (a i : ℤ) :
    ψ.scaleApp a i ≫ scaleCongrApp γ a i = ψ'.scaleApp a i := by
  simp only [scaleApp, Category.assoc]
  rw [powPowIso_scaleCongrApp, ← Category.assoc (ψ.app (i * a)), hγ (i * a)]

end Twisting

namespace Quadruple

/-- The transitions of strictly equivalent quadruples are strictly equivalent. -/
theorem StrictlyEquivalent.scale {P Q : Quadruple f A d} (h : StrictlyEquivalent P Q) {a : ℤ}
    (ha : 0 < a) : StrictlyEquivalent (P.scale ha) (Q.scale ha) := by
  obtain ⟨γ, hψ⟩ := (strictlyEquivalent_iff_exists_hom P Q).mp h
  refine (strictlyEquivalent_iff_exists_hom _ _).mpr ⟨scaleCongrIso γ a, fun i ↦ ?_⟩
  exact Twisting.scaleApp_comp_scaleCongrApp P.twisting Q.twisting γ.hom
    (fun n ↦ hψ n) a i

/-- If `(p, q)` is a multiple of `(a, 1)`, then `p = q a`. -/
private theorem eq_mul_of_isScaledPair_one {a p q : ℤ} (h : IsScaledPair a 1 p q) :
    p = q * a := by
  obtain ⟨n, hp, hq⟩ := h
  subst hp
  subst hq
  ring

/-- A quadruple and its transition to degree `a d` are compatible at `(a, 1)`. -/
theorem compatibleAt_scale (P : Quadruple f A d) {a : ℤ} (ha : 0 < a) :
    CompatibleAt P (P.scale ha) a 1 := by
  refine ⟨by ring, fun p q h ↦ powPairIso P.L a (eq_mul_of_isScaledPair_one h), ?_, ?_, ?_⟩
  · intro p q p' q' h h'
    have hs : p + p' = (q + q') * a := by
      rw [eq_mul_of_isScaledPair_one h, eq_mul_of_isScaledPair_one h']; ring
    have hpm := powPairIso_mul P.L a (eq_mul_of_isScaledPair_one h)
      (eq_mul_of_isScaledPair_one h') hs (rfl : p + p' = p + p')
    have he : (mulPairIso P.L (rfl : p + p' = p + p')).hom =
        SheafOfModules.GradedAlgebra.mulSheaf (laurent P.L) p p' := by
      rw [mulSheaf_laurent]
      exact Category.comp_id _
    exact hpm.symm.trans (congrArg (fun z ↦ z ≫ (powPairIso P.L a hs).hom) he)
  · exact powPairIso_oneHom P.L a
  · intro p q h
    have hp : p = q * a := eq_mul_of_isScaledPair_one h
    have hr := P.twisting.app_reindex hp
    have key : P.twisting.app p ≫ (powPairIso P.L a hp).hom =
        (pullbackFunctor (ringedSpaceHom f)).map
            (eqToHom (congrArg A.piece (show p * d = q * (a * d) by rw [hp]; ring))) ≫
          P.twisting.scaleApp a q := by
      simp only [Twisting.scaleApp, powPairIso, Iso.trans_hom,
        CategoryTheory.eqToHom_map, eqToHom_trans_assoc]
      rw [← Category.assoc, hr, Category.assoc]
      simp only [CategoryTheory.eqToHom_map]
    exact key

/-- A quadruple is equivalent to its transition to degree `a d`. -/
theorem equivalent_scale (P : Quadruple f A d) {a : ℤ} (ha : 0 < a) :
    Equivalent P (P.scale ha) := by
  have h := (P.compatibleAt_scale ha).mul_left d
  rw [mul_comm d a, mul_one] at h
  exact h

end Quadruple

/-- The map `F_d(T) → F_{a d}(T)` for `a > 0`, given by the transition of quadruples. -/
def Fd.scale {S T : Scheme.{u}}
    {A : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf S.toRingedSpace)} {d a : ℤ}
    (ha : 0 < a) (ξ : Fd A d T) : Fd A (a * d) T :=
  ⟨ξ.1,
    Quotient.map (sa := Quadruple.setoid ξ.1 A d) (sb := Quadruple.setoid ξ.1 A (a * d))
      (fun P ↦ P.scale ha) (fun _ _ h ↦ Quadruple.StrictlyEquivalent.scale h ha) ξ.2⟩

/-- The map `Fd.scale ha` sends the class of `P` to that of its transition. -/
@[simp] theorem Fd.scale_mk {S T : Scheme.{u}}
    {A : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf S.toRingedSpace)} {d a : ℤ}
    (ha : 0 < a) (f : T ⟶ S) (P : Quadruple f A d) :
    Fd.scale ha (Fd.mk f P) = Fd.mk f (P.scale ha) := rfl

/-- The structure morphism of a class does not change under `Fd.scale`. -/
@[simp] theorem Fd.scale_fst {S T : Scheme.{u}}
    {A : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf S.toRingedSpace)} {d a : ℤ}
    (ha : 0 < a) (ξ : Fd A d T) : (Fd.scale ha ξ).1 = ξ.1 := rfl

/-- A quadruple and its transition have the same class in `F(T)`. -/
theorem F.mk_scale {S T : Scheme.{u}}
    {A : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf S.toRingedSpace)} {d : ℤ}
    (hd : 0 < d) {f : T ⟶ S} (P : Quadruple f A d) {a : ℤ} (ha : 0 < a) :
    F.mk f hd P = F.mk f (mul_pos ha hd) (P.scale ha) :=
  F.mk_eq_mk_of_equivalent hd (mul_pos ha hd) (P.equivalent_scale ha)

/-- The maps `F_d(T) → F_{a d}(T)` are compatible with the maps to `F(T)`. -/
theorem Fd.toF_scale {S T : Scheme.{u}}
    {A : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf S.toRingedSpace)} {d a : ℤ}
    (hd : 0 < d) (ha : 0 < a) (ξ : Fd A d T) :
    Fd.toF (mul_pos ha hd) (Fd.scale ha ξ) = Fd.toF hd ξ := by
  obtain ⟨f, x⟩ := ξ
  induction x using Quotient.ind with
  | _ P => exact (F.mk_scale hd P ha).symm

end Scale

end DCAG.AlgebraicGeometry.RelativeProjQcohSheaf
