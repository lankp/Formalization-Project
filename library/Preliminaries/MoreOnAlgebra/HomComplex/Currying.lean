/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/HomComplex/Currying.lean
StacksFrontier/Homology/HomComplex/Evaluation/TensorHom/ProjectiveComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Monoidal.Closed.Basic
public import Preliminaries.MoreOnAlgebra.HomComplex.Basic
public import Preliminaries.MoreOnAlgebra.HomComplex.KoszulBraiding

/-!
# Currying for Hom complexes

`R` is a commutative ring, and `K`, `L`, `M` are cochain complexes of `R`-modules.  A cochain
`α : K ⟶ Hom^•(L, M)` corresponds to the cochain `x ⊗ y ↦ α(x)(y)` out of the total complex `K ⊗ L`.
So `Hom^•(L, -)` is right adjoint to `- ⊗ L`.

## Main definitions

* `curryIso`: `Hom^•(K, Hom^•(L, M)) ≅ Hom^•(K ⊗ L, M)`.
* `DCAG.HomComplex.MonoidalClosed.homComplexFunctor`: the functor `Hom^•(L, -)`.
* `DCAG.HomComplex.MonoidalClosed.tensorHomEquiv`: the bijection
  `(K ⟶ Hom^•(L, M)) ≃ (K ⊗ L ⟶ M)`.
* `DCAG.HomComplex.MonoidalClosed.evaluation`: the map `Hom^•(L, M) ⊗ L ⟶ M`.

## Main results

* `curryIso_hom_apply`: the value of `curryIso` on `x ⊗ y`.
* `curryIso_naturality_left`, `curryIso_naturality_middle` and
  `curryIso_naturality_right`: naturality in the three complexes.

## References

* [Stacks: Tag 0A5Y](https://stacks.math.columbia.edu/tag/0A5Y)
-/

@[expose] public section

open CategoryTheory MonoidalCategory CochainComplex CochainComplex.HomComplex HomologicalComplex
  TensorProduct DCAG.HomComplex.TensorHomMap

universe u

namespace DCAG.HomComplex.Currying

variable {R : Type u} [CommRing R] {K K' L L' M M' : CochainComplex (ModuleCat.{u} R) ℤ}

/-! ## Degreewise currying -/

/-- Two cochains out of `Tot(K ⊗ L)` agree if they agree on every pure tensor of every summand. -/
private theorem cochain_tensor_ext {n : ℤ} {f g : Cochain (K ⊗ L) M n}
    (h : ∀ (r s t p : ℤ) (hrs : r + s = t) (htp : t + n = p) (x : K.X r) (y : L.X s),
      (f.v t p htp).hom ((ιTensorObj K L r s t hrs).hom (x ⊗ₜ[R] y)) =
        (g.v t p htp).hom ((ιTensorObj K L r s t hrs).hom (x ⊗ₜ[R] y))) : f = g :=
  Cochain.ext _ _ fun t p htp ↦ mapBifunctor.hom_ext fun r s hrs ↦
    ModuleCat.hom_ext <| TensorProduct.ext' fun x y ↦ h r s t p hrs htp x y

/-- Two cochains into a Hom complex agree if their values agree on every element. -/
private theorem cochain_hom_ext {n : ℤ} {f g : Cochain K (HomComplexR R L M) n}
    (h : ∀ (r q s p : ℤ) (hrq : r + n = q) (hsp : s + q = p) (x : K.X r) (y : L.X s),
      (((f.v r q hrq).hom x).v s p hsp).hom y = (((g.v r q hrq).hom x).v s p hsp).hom y) :
    f = g :=
  Cochain.ext _ _ fun r q hrq ↦ ModuleCat.hom_ext <| LinearMap.ext fun x ↦
    Cochain.ext _ _ fun s p hsp ↦ ModuleCat.hom_ext <| LinearMap.ext fun y ↦
      h r q s p hrq hsp x y

/-- The bilinear map `(x, y) ↦ α(x)(y)` on `K^r × L^s`. -/
noncomputable def pairing {n : ℤ} (α : Cochain K (HomComplexR R L M) n) (r s q p : ℤ)
    (hrq : r + n = q) (hsp : s + q = p) : K.X r →ₗ[R] L.X s →ₗ[R] M.X p :=
  LinearMap.mk₂ R (fun x y ↦ (((α.v r q hrq).hom x).v s p hsp).hom y)
    (by intros; rw [map_add]; rfl) (by intros; rw [map_smul]; rfl)
    (by intros; simp only [map_add]) (by intros; simp only [map_smul])

/-- The transpose of a cochain `α : K ⟶ Hom^•(L, M)` of degree `n`. -/
noncomputable def curryCochainFn {n : ℤ} (α : Cochain K (HomComplexR R L M) n) :
    Cochain (K ⊗ L) M n :=
  Cochain.mk fun t p htp ↦ GradedObject.Monoidal.tensorObjDesc fun r s hrs ↦
    ModuleCat.ofHom <| TensorProduct.lift <| pairing α r s (r + n) p rfl (by lia)

private lemma curryCochainFn_apply {n r s t p : ℤ} (hrs : r + s = t) (htp : t + n = p)
    (α : Cochain K (HomComplexR R L M) n) (x : K.X r) (y : L.X s) :
    ((curryCochainFn α).v t p htp).hom ((ιTensorObj K L r s t hrs).hom (x ⊗ₜ[R] y)) =
      (((α.v r (r + n) (by lia)).hom x).v s p (by lia)).hom y :=
  congr($(GradedObject.Monoidal.ι_tensorObjDesc (fun r s (_ : r + s = t) ↦ ModuleCat.ofHom <|
    TensorProduct.lift <| pairing α r s (r + n) p rfl (by lia)) r s hrs).hom (x ⊗ₜ[R] y))

/-- Degreewise currying `Hom^n(K, Hom^•(L, M)) ⟶ Hom^n(Tot(K ⊗ L), M)`. -/
noncomputable def curryCochain (K L M : CochainComplex (ModuleCat.{u} R) ℤ) (n : ℤ) :
    Cochain K (HomComplexR R L M) n →ₗ[R] Cochain (K ⊗ L) M n where
  toFun := curryCochainFn
  map_add' α β := by
    refine cochain_tensor_ext fun r s t p hrs htp x y ↦ ?_
    refine (curryCochainFn_apply hrs htp _ x y).trans ?_
    refine .trans ?_ congr($(curryCochainFn_apply hrs htp α x y) +
      $(curryCochainFn_apply hrs htp β x y)).symm
    rfl
  map_smul' a α := by
    exact cochain_tensor_ext fun r s t p hrs htp x y ↦
    (curryCochainFn_apply hrs htp _ x y).trans congr(a • $(curryCochainFn_apply hrs htp α x y)).symm

/-- `curryCochain` on the summand `K^r ⊗ L^s` of `Tot^t(K ⊗ L)`. -/
lemma curryCochain_apply (K L M : CochainComplex (ModuleCat.{u} R) ℤ) (n r s t p q : ℤ)
    (hrs : r + s = t) (htp : t + n = p) (hrq : r + n = q)
    (α : Cochain K (HomComplexR R L M) n) (x : K.X r) (y : L.X s) :
    ((curryCochain K L M n α).v t p htp).hom ((ιTensorObj K L r s t hrs).hom (x ⊗ₜ[R] y)) =
      (((α.v r q hrq).hom x).v s p (by lia)).hom y := by
  subst q
  exact curryCochainFn_apply hrs htp α x y

/-- The transpose of a cochain `β` out of the total complex, `x ↦ (y ↦ β(x ⊗ y))`. -/
noncomputable def uncurryCochain {n : ℤ} (β : Cochain (K ⊗ L) M n) :
    Cochain K (HomComplexR R L M) n :=
  Cochain.mk fun r q hrq ↦ ModuleCat.ofHom
    { toFun x := Cochain.mk fun s p hsp ↦ ModuleCat.ofHom
        ((β.v (r + s) p (by lia)).hom.comp
          ((ιTensorObj K L r s (r + s) rfl).hom.comp (TensorProduct.mk R _ _ x)))
      map_add' x y := Cochain.ext _ _ fun s p hsp ↦ ModuleCat.hom_ext <| LinearMap.ext fun z ↦ by
        exact (congrArg (fun w ↦ (β.v (r + s) p _).hom ((ιTensorObj K L r s (r + s) rfl).hom w))
          (TensorProduct.add_tmul x y z)).trans ((congrArg _ (map_add _ _ _)).trans (map_add _ _ _))
      map_smul' a x := Cochain.ext _ _ fun s p hsp ↦ ModuleCat.hom_ext <| LinearMap.ext fun z ↦ by
        change (β.v (r + s) p _).hom ((ιTensorObj K L r s (r + s) rfl).hom ((a • x) ⊗ₜ[R] z)) = _
        rw [← TensorProduct.smul_tmul', map_smul, map_smul]
        rfl }

/-- Currying is bijective in each degree. -/
noncomputable def cochainCurryEquiv (K L M : CochainComplex (ModuleCat.{u} R) ℤ) (n : ℤ) :
    Cochain K (HomComplexR R L M) n ≃ₗ[R] Cochain (K ⊗ L) M n where
  __ := curryCochain K L M n
  invFun := uncurryCochain
  left_inv α := by
    exact cochain_hom_ext fun r q s p hrq hsp x y ↦
    curryCochain_apply K L M n r s (r + s) p q rfl (by lia) hrq α x y
  right_inv β := by
    refine cochain_tensor_ext fun r s t p hrs htp x y ↦ ?_
    subst t
    exact curryCochain_apply K L M n r s (r + s) p (r + n) rfl htp rfl (uncurryCochain β) x y

/-! ## Compatibility with the differentials -/

/-- The value of `δ` on a homogeneous element, with the intermediate degree named. -/
private lemma delta_v_apply (n m : ℤ) (hnm : n + 1 = m)
    (α : Cochain K L n) (p q a : ℤ) (hpq : p + m = q) (ha : a = q - 1) (x : K.X p) :
    ((δ n m α).v p q hpq).hom x =
      (L.d a q).hom ((α.v p a (by lia)).hom x) +
        m.negOnePow • ((α.v (p + 1) q (by lia)).hom ((K.d p (p + 1)).hom x)) := by
  exact ConcreteCategory.congr_hom (δ_v n m hnm α p q hpq a (p + 1) ha rfl) _

/-- The differential of the total complex on a pure tensor in the summand `K^r ⊗ L^s`. -/
private lemma tensor_d_apply (r s t : ℤ) (hrs : r + s = t) (x : K.X r) (y : L.X s) :
    ((K ⊗ L).d t (t + 1)).hom ((ιTensorObj K L r s t hrs).hom (x ⊗ₜ[R] y)) =
      (ιTensorObj K L (r + 1) s (t + 1) (by lia)).hom (((K.d r (r + 1)).hom x) ⊗ₜ[R] y) +
      r.negOnePow • (ιTensorObj K L r (s + 1) (t + 1) (by lia)).hom
        (x ⊗ₜ[R] ((L.d s (s + 1)).hom y)) :=
  congr($(CochainComplex.ιTensorObj_d R K L r s t (t + 1) hrs rfl).hom (x ⊗ₜ[R] y))

/-- Currying commutes with the differentials. -/
private lemma curryCochain_comm (n m : ℤ) (h : (ComplexShape.up ℤ).Rel n m) :
    ModuleCat.ofHom (curryCochain K L M n) ≫ (HomComplexR R (K ⊗ L) M).d n m =
      (HomComplexR R K (HomComplexR R L M)).d n m ≫ ModuleCat.ofHom (curryCochain K L M m) := by
  obtain rfl : n + 1 = m := h
  refine ModuleCat.hom_ext <| LinearMap.ext fun α ↦ ?_
  change δ n (n + 1) (curryCochain K L M n α) = curryCochain K L M (n + 1) (δ n (n + 1) α)
  refine cochain_tensor_ext fun r s t p hrs htp x y ↦ ?_
  rw [delta_v_apply _ _ rfl _ _ _ (p - 1) _ rfl, tensor_d_apply]
  simp only [Units.smul_def, map_add, map_zsmul]
  rw [curryCochain_apply K L M n r s t (p - 1) (r + n) hrs (by lia) rfl,
    curryCochain_apply K L M n (r + 1) s (t + 1) p (r + (n + 1)) (by lia) (by lia) (by lia),
    curryCochain_apply K L M n r (s + 1) (t + 1) p (r + n) (by lia) (by lia) rfl,
    curryCochain_apply K L M (n + 1) r s t p (r + (n + 1)) hrs htp rfl,
    delta_v_apply _ _ rfl _ _ _ (r + n) _ (by lia)]
  change _ =
    ((δ (r + n) (r + (n + 1)) ((α.v r (r + n) (by lia)).hom x)).v s p (by lia)).hom y +
      (n + 1).negOnePow •
        (((α.v (r + 1) (r + (n + 1)) (by lia)).hom
          ((K.d r (r + 1)).hom x)).v s p (by lia)).hom y
  refine Eq.trans ?_ (congrArg (· + _) (delta_v_apply _ _ (by lia) _ _ _ (p - 1) _ rfl _)).symm
  simp only [Units.smul_def, smul_add, smul_smul, Int.negOnePow_add, Units.val_mul]
  simp only [mul_comm, mul_left_comm]
  abel


/-! ## The currying isomorphism -/

/-- **Stacks 0A5Y**.
The canonical tensor–Hom currying isomorphism of complexes of `R`-modules
`Hom^•(K, Hom^•(L, M)) ≅ Hom^•(Tot(K ⊗_R L), M)`, given in each degree by transposing a
degreewise linear map. -/
@[stacks 0A5Y]
noncomputable def curryIso (K L M : CochainComplex (ModuleCat.{u} R) ℤ) :
    HomComplexR R K (HomComplexR R L M) ≅ HomComplexR R (K ⊗ L) M :=
  HomologicalComplex.Hom.isoOfComponents (fun n ↦ (cochainCurryEquiv K L M n).toModuleIso) (by
    exact fun _ _ h ↦ curryCochain_comm _ _ h)

/-- **Stacks 0A5Y**.
The currying isomorphism sends a cochain `α` to the cochain whose value on the summand
`K^r ⊗ L^s` of `Tot^t(K ⊗ L)` is `x ⊗ y ↦ α^r(x)(y)`. This determines it in every degree and on
every summand. -/
@[stacks 0A5Y]
lemma curryIso_hom_apply (K L M : CochainComplex (ModuleCat.{u} R) ℤ) (n r s t p : ℤ)
    (hrs : r + s = t) (htp : t + n = p)
    (α : Cochain K (HomComplexR R L M) n) (x : K.X r) (y : L.X s) :
    ((((curryIso K L M).hom.f n).hom α).v t p htp).hom
        ((ιTensorObj K L r s t hrs).hom (x ⊗ₜ[R] y)) =
      (((α.v r (r + n) (by lia)).hom x).v s p (by lia)).hom y :=
  curryCochain_apply K L M n r s t p (r + n) hrs htp rfl α x y

/-! ## Naturality -/

/-- The `(p, q)` component of `g^* z` is `g^p` followed by the `(p, q)` component of `z`. -/
lemma precomp_v {K K' L : CochainComplex (ModuleCat.{u} R) ℤ} (f : K' ⟶ K) (n : ℤ)
    (z : Cochain K L n) (p q : ℤ) (hpq : p + n = q) :
    (((precomp R K' K L f).f n).hom z).v p q hpq = f.f p ≫ z.v p q
      hpq := by
  rw [precomp_f_apply,
    Cochain.comp_v _ _ (zero_add n) p p q (add_zero p) hpq, Cochain.ofHom_v]

/-- The `(p, q)` component of `h_* z` is the `(p, q)` component of `z` followed by `h^q`. -/
lemma postcomp_v {K L L' : CochainComplex (ModuleCat.{u} R) ℤ} (f : L ⟶ L') (n : ℤ)
    (z : Cochain K L n) (p q : ℤ) (hpq : p + n = q) :
    (((postcomp R K L L' f).f n).hom z).v p q hpq = z.v p q hpq ≫ f.f
      q := by
  rw [postcomp_f_apply,
    Cochain.comp_v _ _ (add_zero n) p q q hpq (add_zero q), Cochain.ofHom_v]

/-- The morphism `f ⊗ g` of total complexes on a pure tensor. -/
lemma tensorHom_apply (f : K ⟶ K') (g : L ⟶ L') (p q n : ℤ) (h : p + q = n) (x : K.X p)
    (y : L.X q) :
    (f ⊗ₘ g).f n ((ιTensorObj K L p q n h).hom (x ⊗ₜ[R] y)) =
      (ιTensorObj K' L' p q n h).hom ((f.f p).hom x ⊗ₜ[R] (g.f q).hom y) :=
  congr($(CochainComplex.ιTensorObj_tensorHom R f g p q n h).hom (x ⊗ₜ[R] y))

/-- **Stacks 0A5Y**.  Currying is natural in the first complex. -/
@[stacks 0A5Y]
lemma curryIso_naturality_left (f : K' ⟶ K) :
    precomp R K' K (HomComplexR R L M) f ≫ (curryIso K' L M).hom =
      (curryIso K L M).hom ≫ precomp R (K' ⊗ L) (K ⊗ L) M (f ▷ L) := by
  refine HomologicalComplex.hom_ext _ _ fun n ↦ ModuleCat.hom_ext <| LinearMap.ext fun α ↦
    cochain_tensor_ext fun r s t p hrs htp x y ↦ ?_
  refine (curryIso_hom_apply K' L M n r s t p hrs htp _ x y).trans ?_
  refine .trans ?_ congr($(precomp_v (f ▷ L) n (curryCochain K L M n α) t p htp).hom
    ((ιTensorObj K' L r s t hrs).hom (x ⊗ₜ[R] y))).symm
  refine .trans ?_ (congrArg (((curryCochain K L M n α).v t p htp).hom)
    (tensorHom_apply f (𝟙 L) r s t hrs x y)).symm
  refine .trans ?_ (curryIso_hom_apply K L M n r s t p hrs htp α (f.f r x) y).symm
  exact congr((Cochain.v (n := r + n) ($(precomp_v f n α r (r + n) rfl).hom x) s p
    (by lia)).hom y)

/-- **Stacks 0A5Y**.  Currying is natural in the middle complex. -/
@[stacks 0A5Y]
lemma curryIso_naturality_middle (f : L' ⟶ L) :
    postcomp R K (HomComplexR R L M) (HomComplexR R L' M)
        (precomp R L' L M f) ≫ (curryIso K L' M).hom =
      (curryIso K L M).hom ≫ precomp R (K ⊗ L') (K ⊗ L) M (K ◁ f) := by
  refine HomologicalComplex.hom_ext _ _ fun n ↦ ModuleCat.hom_ext <| LinearMap.ext fun α ↦
    cochain_tensor_ext fun r s t p hrs htp x y ↦ ?_
  refine (curryIso_hom_apply K L' M n r s t p hrs htp _ x y).trans ?_
  refine .trans ?_ congr($(precomp_v (K ◁ f) n (curryCochain K L M n α) t p htp).hom
    ((ιTensorObj K L' r s t hrs).hom (x ⊗ₜ[R] y))).symm
  refine .trans ?_ (congrArg (((curryCochain K L M n α).v t p htp).hom)
    (tensorHom_apply (𝟙 K) f r s t hrs x y)).symm
  refine .trans ?_ (curryIso_hom_apply K L M n r s t p hrs htp α x (f.f s y)).symm
  refine congr((Cochain.v (n := r + n)
    ($(postcomp_v (precomp R L' L M f) n α r (r + n) rfl).hom x) s p (by lia)).hom y).trans ?_
  exact congr($(precomp_v f (r + n) ((α.v r (r + n) rfl).hom x) s p (by lia)).hom y)

/-- **Stacks 0A5Y**.  Currying is natural in the target. -/
@[stacks 0A5Y]
lemma curryIso_naturality_right (f : M ⟶ M') :
    postcomp R K (HomComplexR R L M) (HomComplexR R L M')
        (postcomp R L M M' f) ≫ (curryIso K L M').hom =
      (curryIso K L M).hom ≫ postcomp R (K ⊗ L) M M' f := by
  refine HomologicalComplex.hom_ext _ _ fun n ↦ ModuleCat.hom_ext <| LinearMap.ext fun α ↦
    cochain_tensor_ext fun r s t p hrs htp x y ↦ ?_
  refine (curryIso_hom_apply K L M' n r s t p hrs htp _ x y).trans ?_
  refine .trans ?_ congr($(postcomp_v f n (curryCochain K L M n α) t p htp).hom
    ((ιTensorObj K L r s t hrs).hom (x ⊗ₜ[R] y))).symm
  refine .trans ?_ congr(f.f p $(curryIso_hom_apply K L M n r s t p hrs htp α x y)).symm
  refine congr((Cochain.v (n := r + n)
    ($(postcomp_v (postcomp R L M M' f) n α r (r + n) rfl).hom x) s p (by lia)).hom y).trans ?_
  exact congr($(postcomp_v f (r + n) ((α.v r (r + n) rfl).hom x) s p (by lia)).hom y)

end DCAG.HomComplex.Currying

open DCAG.HomComplex.Currying

namespace DCAG.HomComplex.MonoidalClosed

section

variable {R : Type u} [CommRing R]

/-! ## The Hom complex as an internal Hom -/

/-- The functor `Hom^•(L, -)` on cochain complexes, acting on morphisms by postcomposition. -/
noncomputable def homComplexFunctor (L : CochainComplex (ModuleCat.{u} R) ℤ) :
    CochainComplex (ModuleCat.{u} R) ℤ ⥤ CochainComplex (ModuleCat.{u} R) ℤ where
  obj M := HomComplexR R L M
  map f := postcomp R L _ _ f
  map_id M := by
    ext n z
    change z.comp (Cochain.ofHom (𝟙 M)) (add_zero n) = z
    exact Cochain.comp_id z
  map_comp f g := by
    ext n z
    change z.comp (Cochain.ofHom (f ≫ g)) (add_zero n) =
      (z.comp (Cochain.ofHom f) (add_zero n)).comp (Cochain.ofHom g) (add_zero n)
    rw [Cochain.ofHom_comp]
    exact (Cochain.comp_assoc_of_second_is_zero_cochain _ _ _ _).symm

/-- A morphism of Hom complexes carries a morphism of complexes `A ⟶ B` to a morphism
`A' ⟶ B'`: it sends the degree-zero cocycle `Cochain.ofHom g` to a degree-zero cocycle, because
a morphism of complexes commutes with `δ`. -/
noncomputable def homMap {A B A' B' : CochainComplex (ModuleCat.{u} R) ℤ}
    (f : HomComplexR R A B ⟶ HomComplexR R A' B') (g : A ⟶ B) : A' ⟶ B' :=
  Cocycle.homOf (Cocycle.mk ((f.f 0).hom (Cochain.ofHom g)) 1 rfl (by
    have h := congrArg (fun k ↦ k.hom (Cochain.ofHom g)) (f.comm 0 1)
    change δ 0 1 ((f.f 0).hom (Cochain.ofHom g)) = 0
    change δ 0 1 ((f.f 0).hom (Cochain.ofHom g)) =
      (f.f 1).hom (δ 0 1 (Cochain.ofHom g)) at h
    exact h.trans ((congrArg (f.f 1).hom (δ_ofHom _)).trans (map_zero _))))

/-- The cochain of `homMap f g` is the image under `f` of the cochain of `g`. -/
lemma ofHom_homMap {A B A' B' : CochainComplex (ModuleCat.{u} R) ℤ}
    (f : HomComplexR R A B ⟶ HomComplexR R A' B') (g : A ⟶ B) :
    Cochain.ofHom (homMap f g) = (f.f 0).hom (Cochain.ofHom g) :=
  Cocycle.cochain_ofHom_homOf_eq_coe _

/-- An isomorphism of Hom complexes induces a bijection on morphisms of complexes. -/
noncomputable def homEquiv {A B A' B' : CochainComplex (ModuleCat.{u} R) ℤ}
    (e : HomComplexR R A B ≅ HomComplexR R A' B') : (A ⟶ B) ≃ (A' ⟶ B') where
  toFun := homMap e.hom
  invFun := homMap e.inv
  left_inv g := Cochain.ofHom_injective <| by
    rw [ofHom_homMap, ofHom_homMap]
    exact congrArg (fun f ↦ (f.f 0).hom (Cochain.ofHom g)) e.hom_inv_id
  right_inv g := Cochain.ofHom_injective <| by
    rw [ofHom_homMap, ofHom_homMap]
    exact congrArg (fun f ↦ (f.f 0).hom (Cochain.ofHom g)) e.inv_hom_id

/-- The tensor–Hom adjunction bijection `(K ⟶ Hom^•(L, M)) ≃ (Tot(K ⊗ L) ⟶ M)`, induced by the
currying isomorphism `DCAG.HomComplex.Currying.curryIso` of Hom complexes. -/
noncomputable abbrev tensorHomEquiv (K L M : CochainComplex (ModuleCat.{u} R) ℤ) :
    (K ⟶ HomComplexR R L M) ≃ (K ⊗ L ⟶ M) :=
  homEquiv (curryIso K L M)

/-- The cochain of the transpose of `g` is the currying isomorphism applied to the cochain
of `g`. -/
lemma ofHom_tensorHomEquiv (K L M : CochainComplex (ModuleCat.{u} R) ℤ)
    (g : K ⟶ HomComplexR R L M) :
    Cochain.ofHom (tensorHomEquiv K L M g) =
      ((curryIso K L M).hom.f 0).hom (Cochain.ofHom g) :=
  ofHom_homMap _ _

/-- Precomposition acts on degree-zero cochains of morphisms by composition. -/
lemma precomp_ofHom {A B C : CochainComplex (ModuleCat.{u} R) ℤ} (f : A ⟶ B) (g : B ⟶ C) :
    ((precomp R A B C f).f 0).hom (Cochain.ofHom g) = Cochain.ofHom
      (f ≫ g) :=
  (Cochain.ofHom_comp f g).symm

/-- Postcomposition acts on degree-zero cochains of morphisms by composition. -/
lemma postcomp_ofHom {A B C : CochainComplex (ModuleCat.{u} R) ℤ} (f : A ⟶ B) (g : B ⟶ C) :
    ((postcomp R A B C g).f 0).hom (Cochain.ofHom f) = Cochain.ofHom
      (f ≫ g) :=
  (Cochain.ofHom_comp f g).symm

/-- The transpose bijection is natural in the source complex. -/
lemma tensorHomEquiv_naturality_left {K K' L M : CochainComplex (ModuleCat.{u} R) ℤ}
    (f : K' ⟶ K) (g : K ⟶ HomComplexR R L M) :
    tensorHomEquiv K' L M (f ≫ g) = f ▷ L ≫ tensorHomEquiv K L M g := Cochain.ofHom_injective <| by
  rw [ofHom_tensorHomEquiv, ← precomp_ofHom f g,
    ← precomp_ofHom (f ▷ L) (tensorHomEquiv K L M g), ofHom_tensorHomEquiv]
  exact congrArg (fun k ↦ (k.f 0).hom (Cochain.ofHom g))
    (curryIso_naturality_left f)

/-- The transpose bijection is natural in the target complex. -/
lemma tensorHomEquiv_naturality_right {K L M M' : CochainComplex (ModuleCat.{u} R) ℤ}
    (g : K ⟶ HomComplexR R L M) (f : M ⟶ M') :
    tensorHomEquiv K L M' (g ≫ postcomp R L M M' f) =
      tensorHomEquiv K L M g ≫ f := Cochain.ofHom_injective <| by
  rw [ofHom_tensorHomEquiv, ← postcomp_ofHom g,
    ← postcomp_ofHom (tensorHomEquiv K L M g) f, ofHom_tensorHomEquiv]
  exact congrArg (fun k ↦ (k.f 0).hom (Cochain.ofHom g))
    (curryIso_naturality_right f)

/-- The transpose bijection is natural in the second complex. -/
lemma tensorHomEquiv_naturality_middle {K L L' M : CochainComplex (ModuleCat.{u} R) ℤ}
    (f : L' ⟶ L) (g : K ⟶ HomComplexR R L M) :
    tensorHomEquiv K L' M (g ≫ precomp R L' L M f) = K ◁ f ≫ tensorHomEquiv K L M g :=
  Cochain.ofHom_injective <| by
    rw [ofHom_tensorHomEquiv, ← postcomp_ofHom g, ← precomp_ofHom (K ◁ f), ofHom_tensorHomEquiv]
    exact congr(($(curryIso_naturality_middle f).f 0).hom (Cochain.ofHom g))

/-- The transpose of `g` sends `x ⊗ y` to `g(x)(y)`. -/
lemma tensorHomEquiv_apply {K L M : CochainComplex (ModuleCat.{u} R) ℤ}
    (g : K ⟶ HomComplexR R L M) (r s t : ℤ) (h : r + s = t) (x : K.X r) (y : L.X s) :
    (tensorHomEquiv K L M g).f t ((ιTensorObj K L r s t h).hom (x ⊗ₜ[R] y)) =
      (((g.f r).hom x : Cochain L M r).v s t (by lia)).hom y := by
  have := curryCochain_apply K L M 0 r s t t r h (add_zero t) (add_zero r) (Cochain.ofHom g) x y
  rw [Cochain.ofHom_v] at this
  rw [← Cochain.ofHom_v (tensorHomEquiv K L M g), ofHom_tensorHomEquiv]
  exact this

/-- The evaluation `Hom^•(L, M) ⊗ L ⟶ M`. -/
noncomputable def evaluation (L M : CochainComplex (ModuleCat.{u} R) ℤ) :
    HomComplexR R L M ⊗ L ⟶ M :=
  tensorHomEquiv _ L M (𝟙 _)

/-- The evaluation sends `φ ⊗ y` to `φ(y)`. -/
lemma evaluation_apply {L M : CochainComplex (ModuleCat.{u} R) ℤ} {r s t : ℤ} (h : r + s = t)
    (φ : Cochain L M r) (y : L.X s) :
    (evaluation L M).f t ((ιTensorObj (HomComplexR R L M) L r s t h).hom (φ ⊗ₜ[R] y)) =
      (φ.v s t (by lia)).hom y :=
  tensorHomEquiv_apply (𝟙 _) r s t h φ y

/-- A transpose is the evaluation after `g ⊗ L`. -/
lemma tensorHomEquiv_eq {K L M : CochainComplex (ModuleCat.{u} R) ℤ}
    (g : K ⟶ HomComplexR R L M) : tensorHomEquiv K L M g = g ▷ L ≫ evaluation L M := by
  rw [evaluation, ← tensorHomEquiv_naturality_left, Category.comp_id]

/-- The evaluation `Hom^•(L, M) ⊗ L ⟶ M` is natural in `M`. -/
@[reassoc]
lemma whiskerRight_postcomp_evaluation (L : CochainComplex (ModuleCat.{u} R) ℤ)
    {M M' : CochainComplex (ModuleCat.{u} R) ℤ} (f : M ⟶ M') :
    postcomp R L M M' f ▷ L ≫ evaluation L M' = evaluation L M ≫ f := by
  rw [← tensorHomEquiv_eq, evaluation, ← tensorHomEquiv_naturality_right, Category.id_comp]

/-- The evaluation `Hom^•(L, M) ⊗ L ⟶ M` is dinatural in `L`. -/
@[reassoc]
lemma whiskerRight_precomp_evaluation {L L' : CochainComplex (ModuleCat.{u} R) ℤ} (f : L' ⟶ L)
    (M : CochainComplex (ModuleCat.{u} R) ℤ) :
    precomp R L' L M f ▷ L' ≫ evaluation L' M = HomComplexR R L M ◁ f ≫ evaluation L M := by
  rw [← tensorHomEquiv_eq, evaluation, ← tensorHomEquiv_naturality_middle, Category.id_comp]

/-- The map `K ⟶ Hom^•(L, K ⊗ L)` is the transpose of the identity. -/
lemma tensorHomEquiv_Phi (K L : CochainComplex (ModuleCat.{u} R) ℤ) :
    tensorHomEquiv K L (K ⊗ L) (Phi R K L) = 𝟙 _ := by
  ext n : 1
  refine mapBifunctor.hom_ext fun p q hpq ↦ ModuleCat.hom_ext <| TensorProduct.ext' fun x y ↦ ?_
  exact tensorHomEquiv_apply (Phi R K L) p q n hpq x y

end

end DCAG.HomComplex.MonoidalClosed
