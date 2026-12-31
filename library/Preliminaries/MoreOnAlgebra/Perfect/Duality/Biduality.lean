/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/Perfect/Duality/Biduality.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Preliminaries.MoreOnAlgebra.Perfect.Duality.DerivedDual

/-!
# Biduality for perfect complexes

Let `A` be a commutative ring and let `K` be a perfect object of `D(A)`.  The canonical morphism
`K ⟶ (Kᵛ)ᵛ` is an isomorphism; this is one of the statements of [Stacks 07VI].

A bounded complex `P` of finite projective modules represents `K`, and `RHom(P, L)` is the Hom
complex `Hom^•(P, L)`.  There the morphism is the biduality of complexes, up to sign the biduality
of finite projective modules in each degree.

## Main definitions

* `DCAG.Perfect.uncurryComplex`: the morphism `A ⊗ P ⟶ M` that belongs to `A ⟶ Hom^•(P, M)`.

## Main results

* `DCAG.Perfect.biduality_isIso`: `K ⟶ (Kᵛ)ᵛ` is an isomorphism for `K` perfect.
* `DCAG.Perfect.homEquiv_uncurryComplex`: for `P` bounded above with projective terms, the derived
  tensor-Hom adjunction is the one of complexes.

## References

* [Stacks Project, Tag 07VI](https://stacks.math.columbia.edu/tag/07VI)
* [Stacks Project, Tag 0A66](https://stacks.math.columbia.edu/tag/0A66)
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory CochainComplex CochainComplex.HomComplex
  HomologicalComplex

universe u v w

namespace DCAG.Perfect

open DCAG.DerivedHom DCAG.HomComplex DCAG.HomComplex.MonoidalClosed

variable {R : Type u} [CommRing R]
  [HasDerivedCategory.{w} (ModuleCat.{max u v} (ULift.{v} R))]

/-- The map `A ⟶ Hom^•(A, A)` of complexes. -/
private def unitToEndComplex :
    unitComplex (R := R) ⟶
      CochainComplex.HomComplexR (ULift.{v} R)
        (unitComplex (R := R)) (unitComplex (R := R)) :=
  TensorHomMap.Phi (ULift.{v} R) (unitComplex (R := R)) (unitComplex (R := R)) ≫
    TensorHomMap.map (unitComplex (R := R)) (unitComplex (R := R))
      (unitComplex (R := R) ⊗ unitComplex (R := R)) (unitComplex (R := R))
      (𝟙 (unitComplex (R := R))) (ρ_ (unitComplex (R := R))).hom

/-- The biduality `P ⟶ Hom^•(Hom^•(P, A), A)` of complexes, the evaluation of [Stacks 0A60]. -/
private def bidualityComplex (P : CochainComplex (ModuleCat.{max u v} (ULift.{v} R)) ℤ) :
    P ⟶ CochainComplex.HomComplexR (ULift.{v} R)
      (CochainComplex.HomComplexR (ULift.{v} R) P (unitComplex (R := R)))
        (unitComplex (R := R)) :=
  (λ_ P).inv ≫ (unitToEndComplex (R := R) ▷ P) ≫
    chainEvaluation P (unitComplex (R := R)) (unitComplex (R := R))

set_option backward.isDefEq.respectTransparency false in
private theorem biduality_natural
    {K K' : DerivedCategory (ModuleCat.{max u v} (ULift.{v} R))} (f : K ⟶ K') :
    f ≫ biduality K' = biduality K ≫
      (derivedHomData (R := R)).hom.map
        (((derivedHomData (R := R)).hom.map (f.op, 𝟙 (unitObject (R := R)))).op,
          𝟙 (unitObject (R := R))) := by
  let D := derivedHomData (R := R)
  apply (D.homEquiv K (derivedDual K') (unitObject (R := R))).injective
  rw [D.homEquiv_naturality_left, D.homEquiv_dinaturality]
  simp only [biduality, D, AddEquiv.apply_symm_apply]
  rw [D.tensorSwap_naturality_assoc, D.tensorSwap_naturality_assoc,
    D.evaluation_naturality_left]

section ModelComparison

set_option backward.isDefEq.respectTransparency.types false

variable {S : Type u} [CommRing S]

set_option backward.isDefEq.respectTransparency false

/-- The morphism `A ⊗ P ⟶ M` that belongs to `f : A ⟶ Hom^•(P, M)`.  An abbreviation, so that the
naturality of the adjunction applies. -/
noncomputable abbrev uncurryComplex
    {A P M : CochainComplex (ModuleCat S) ℤ} (f : A ⟶ HomComplexR S P M) :
    A ⊗ P ⟶ M :=
  MonoidalClosed.tensorHomEquiv A P M f

/-- `DCAG.Perfect.uncurryComplex f` maps `x ⊗ y` to `f x y`. -/
theorem uncurryComplex_apply
    {A P M : CochainComplex (ModuleCat S) ℤ} (f : A ⟶ HomComplexR S P M)
    (r s t : ℤ) (h : r + s = t) (x : A.X r) (y : P.X s) :
    (uncurryComplex f).f t ((ιTensorObj A P r s t h).hom (x ⊗ₜ[S] y)) =
      (((f.f r).hom x).v s t (by lia)).hom y := by
  change (((((Currying.curryIso A P M).hom.f 0).hom
    (Cochain.ofHom f)).v t t (add_zero t)).hom
      ((ιTensorObj A P r s t h).hom (x ⊗ₜ[S] y))) = _
  have he := Currying.curryIso_hom_apply A P M 0 r s t t h (add_zero t)
    (Cochain.ofHom f) x y
  have hf (q : ℤ) (hq : r + 0 = q) (hst : s + q = t) :
      ((((Cochain.ofHom f).v r q hq).hom x).v s t hst).hom y =
        (((f.f r).hom x).v s t (by lia)).hom y := by
    have hqr : q = r := by lia
    subst hqr
    rw [Cochain.ofHom_v]
  exact he.trans (hf (r + 0) rfl (by lia))

private theorem transpose_uncurryComplex
    {A P M : CochainComplex (ModuleCat S) ℤ} (f : A ⟶ HomComplexR S P M) :
    TensorHomMap.Phi S A P ≫ TensorHomMap.postcomp S P (A ⊗ P) M
      (uncurryComplex f) = f := by
  refine HomologicalComplex.hom_ext _ _ fun n ↦ ModuleCat.hom_ext <| LinearMap.ext fun x ↦
    Cochain.ext _ _ fun r t hrt ↦ ModuleCat.hom_ext <| LinearMap.ext fun y ↦ ?_
  change (((TensorHomMap.Phiv S A P n x).comp
    (Cochain.ofHom (uncurryComplex f)) (add_zero n)).v r t hrt).hom y = _
  rw [Cochain.comp_zero_cochain_v, Cochain.ofHom_v]
  change (uncurryComplex f).f t ((TensorHomMap.Phiv S A P n x).v r t hrt y) = _
  rw [TensorHomMap.Phiv_v_apply]
  exact uncurryComplex_apply f n r t (by lia) x y

private theorem transpose_postcomp
    (A P M N : CochainComplex (ModuleCat S) ℤ) (h : A ⊗ P ⟶ M) (j : M ⟶ N) :
    (TensorHomMap.Phi S A P ≫ TensorHomMap.postcomp S P (A ⊗ P)
      M h) ≫
        TensorHomMap.map P P M N (𝟙 P) j =
      TensorHomMap.Phi S A P ≫ TensorHomMap.postcomp S P (A ⊗ P)
        N (h ≫ j) := by
  refine HomologicalComplex.hom_ext _ _ fun n ↦ ModuleCat.hom_ext <| LinearMap.ext fun a ↦
    Cochain.ext _ _ fun p q hpq ↦ ?_
  change (((Cochain.ofHom (𝟙 P)).comp
    (((TensorHomMap.Phiv S A P n a).comp (Cochain.ofHom h) (add_zero n)).comp
      (Cochain.ofHom j) (add_zero n)) (zero_add n)).v p q hpq) =
    (((TensorHomMap.Phiv S A P n a).comp (Cochain.ofHom (h ≫ j))
      (add_zero n)).v p q hpq)
  simp only [Cochain.comp_zero_cochain_v, Cochain.zero_cochain_comp_v,
    Cochain.ofHom_v, HomologicalComplex.id_f, HomologicalComplex.comp_f,
    Category.id_comp, Category.assoc]

variable [HasDerivedCategory.{w} (ModuleCat.{u} S)]

private theorem homEquiv_projective_model
    (A P M : CochainComplex (ModuleCat S) ℤ) (b : ℤ) [P.IsStrictlyLE b]
    [∀ n, Module.Projective S (P.X n)] (hP : P.KFlat) (h : A ⊗ P ⟶ M) :
    let D := derivedHomAdjunction (R := S)
    let p := projectiveHomComparison (R := S)
    D.homEquiv (DerivedCategory.Q.obj A) (DerivedCategory.Q.obj P) (DerivedCategory.Q.obj M)
      (DerivedCategory.Q.map (TensorHomMap.Phi S A P ≫
        TensorHomMap.postcomp S P (A ⊗ P) M h) ≫ (p.iso P M b).inv) =
      (D.tensorIso A P hP).hom ≫ DerivedCategory.Q.map h := by
  intro D p
  obtain ⟨I, j, hj, hI⟩ := CochainComplex.exists_quasiIso_isKInjective M
  have : I.IsKInjective := hI
  have : QuasiIso j := hj
  have : IsIso (DerivedCategory.Q.map j) := inferInstance
  apply (cancel_mono (DerivedCategory.Q.map j)).mp
  rw [← D.homEquiv_naturality_right]
  have hc := p.resolution_comparison P M I b j
  change (p.iso P M b).hom ≫ _ = D.hom.map _ ≫ (D.homIso P I).hom at hc
  have hc' := congrArg (fun f ↦ (p.iso P M b).inv ≫ f ≫ (D.homIso P I).inv) hc
  simp only [Iso.inv_hom_id_assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id] at hc'
  rw [Category.assoc, ← hc', ← Category.assoc, ← Functor.map_comp,
    transpose_postcomp]
  have he := congrArg (D.homEquiv (DerivedCategory.Q.obj A)
    (DerivedCategory.Q.obj P) (DerivedCategory.Q.obj I))
    (D.homEquiv_symm_map_eq A P I hP (h ≫ j))
  rw [AddEquiv.apply_symm_apply] at he
  simpa only [DerivedHomData.homIso, DerivedHomData.tensorIso,
    Functor.map_comp, Category.assoc] using he.symm

/-- Let `P` be bounded above with projective terms, so that `RHom(P, M) = Hom^•(P, M)`.  The derived
transpose of `f : A ⟶ Hom^•(P, M)` is `DCAG.Perfect.uncurryComplex f`. -/
theorem homEquiv_uncurryComplex
    (A P M : CochainComplex (ModuleCat S) ℤ) (b : ℤ) [P.IsStrictlyLE b]
    [∀ n, Module.Projective S (P.X n)] (hP : P.KFlat) (f : A ⟶ HomComplexR S P M) :
    let D := derivedHomAdjunction (R := S)
    let p := projectiveHomComparison (R := S)
    D.homEquiv (DerivedCategory.Q.obj A) (DerivedCategory.Q.obj P) (DerivedCategory.Q.obj M)
      (DerivedCategory.Q.map f ≫ (p.iso P M b).inv) =
      (D.tensorIso A P hP).hom ≫ DerivedCategory.Q.map (uncurryComplex f) := by
  simpa only [transpose_uncurryComplex] using
    homEquiv_projective_model A P M b hP (uncurryComplex f)

private theorem biduality_model_of_uncurry
    (P M : CochainComplex (ModuleCat S) ℤ) (b c : ℤ)
    [P.IsStrictlyLE b] [∀ n, Module.Projective S (P.X n)]
    [(HomComplexR S P M).IsStrictlyLE c]
    [∀ n, Module.Projective S ((HomComplexR S P M).X n)]
    (hP : P.KFlat) (hE : (HomComplexR S P M).KFlat)
    (f : P ⟶ HomComplexR S (HomComplexR S P M) M)
    (hf : uncurryComplex f = (Model.complexSwap S P (HomComplexR S P M)).hom ≫
      uncurryComplex (𝟙 (HomComplexR S P M))) :
    let D := derivedHomAdjunction (R := S)
    let p := projectiveHomComparison (R := S)
    let α := (p.iso P M b).hom
    DerivedCategory.Q.map f ≫ (p.iso (HomComplexR S P M) M c).inv ≫
      D.hom.map (α.op, 𝟙 (DerivedCategory.Q.obj M)) =
      (D.homEquiv (DerivedCategory.Q.obj P)
        (D.hom.obj (Opposite.op (DerivedCategory.Q.obj P), DerivedCategory.Q.obj M))
        (DerivedCategory.Q.obj M)).symm
          ((D.tensorSwap (DerivedCategory.Q.obj P)
            (D.hom.obj (Opposite.op (DerivedCategory.Q.obj P), DerivedCategory.Q.obj M))).hom ≫
            D.evaluation (DerivedCategory.Q.obj P) (DerivedCategory.Q.obj M)) := by
  intro D p α
  let E := HomComplexR S P M
  apply (D.homEquiv _ _ _).injective
  rw [AddEquiv.apply_symm_apply, ← Category.assoc, D.homEquiv_dinaturality,
    homEquiv_uncurryComplex P E M c hE f, hf, Functor.map_comp]
  have hs := D.tensorSwap_comparison P E hP hE
  change (D.tensorSwap (DerivedCategory.Q.obj P) (DerivedCategory.Q.obj E)).hom ≫
    (D.tensorIso E P hP).hom = (D.tensorIso P E hE).hom ≫
      DerivedCategory.Q.map (Model.complexSwap S P E).hom at hs
  rw [← reassoc_of% hs, D.tensorSwap_naturality_assoc]
  apply (cancel_epi (D.tensorSwap (DerivedCategory.Q.obj P)
    (D.hom.obj (Opposite.op (DerivedCategory.Q.obj P), DerivedCategory.Q.obj M))).hom).mpr
  have he := homEquiv_uncurryComplex E P M b hP (𝟙 E)
  dsimp only at he
  rw [CategoryTheory.Functor.map_id, Category.id_comp] at he
  change D.homEquiv _ _ _ (p.iso P M b).inv =
    (D.tensorIso E P hP).hom ≫ DerivedCategory.Q.map (uncurryComplex (𝟙 E)) at he
  rw [← he, ← D.homEquiv_naturality_left]
  simp only [α, Iso.hom_inv_id]
  rfl

omit [HasDerivedCategory.{w} (ModuleCat.{u} S)] in
private theorem leftUnitor_inv_f_apply (P : CochainComplex (ModuleCat S) ℤ)
    (n : ℤ) (x : P.X n) :
    (λ_ P).inv.f n x =
      (ιTensorObj (𝟙_ _) P 0 n n (zero_add n)).hom
        (((singleObjXSelf (ComplexShape.up ℤ) 0 (ModuleCat.of S S)).inv.hom (1 : S)) ⊗ₜ[S] x) := by
  change (leftUnitor' P).inv n x = _
  rw [leftUnitor'_inv]
  simp only [ModuleCat.comp_apply, ModuleCat.MonoidalCategory.leftUnitor_inv_apply,
    ModuleCat.MonoidalCategory.whiskerRight_apply]
  rfl

omit [HasDerivedCategory.{w} (ModuleCat.{u} S)] in
private theorem rightUnitor_inv_f_apply (P : CochainComplex (ModuleCat S) ℤ)
    (n : ℤ) (x : P.X n) :
    (ρ_ P).inv.f n x =
      (ιTensorObj P (𝟙_ _) n 0 n (add_zero n)).hom
        (x ⊗ₜ[S] ((singleObjXSelf (ComplexShape.up ℤ) 0 (ModuleCat.of S S)).inv.hom (1 : S))) := by
  change (rightUnitor' P).inv n x = _
  rw [rightUnitor'_inv]
  simp only [ModuleCat.comp_apply, ModuleCat.MonoidalCategory.rightUnitor_inv_apply,
    ModuleCat.MonoidalCategory.whiskerLeft_apply]
  rfl

end ModelComparison

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

omit [HasDerivedCategory.{w} (ModuleCat.{max u v} (ULift.{v} R))] in
private theorem unitToEndComplex_apply
    (x : (unitComplex (R := R)).X 0) :
    let e := singleObjXSelf (ComplexShape.up ℤ) 0 (ModuleCat.of (ULift.{v} R) (ULift.{v} R))
    ((((unitToEndComplex (R := R)).f 0).hom (e.inv.hom 1)).v 0 0 (by lia)).hom x = x := by
  intro e
  change (((Cochain.ofHom (𝟙 (unitComplex (R := R)))).comp
    ((TensorHomMap.Phiv (ULift.{v} R) (unitComplex (R := R)) (unitComplex (R :=
      R)) 0
      (e.inv.hom 1)).comp (Cochain.ofHom (ρ_ (unitComplex (R := R))).hom) (add_zero 0))
        (zero_add 0)).v 0 0 (by lia)).hom x = x
  rw [Cochain.zero_cochain_comp_v, Cochain.ofHom_v, HomologicalComplex.id_f,
    Category.id_comp, Cochain.comp_zero_cochain_v, Cochain.ofHom_v]
  change (ρ_ (unitComplex (R := R))).hom.f 0
    ((TensorHomMap.Phiv (ULift.{v} R) (unitComplex (R := R)) (unitComplex (R :=
      R)) 0
      (e.inv.hom 1)).v 0 0 (by lia) x) = x
  rw [TensorHomMap.Phiv_v_apply]
  have he := rightUnitor_inv_f_apply (unitComplex (R := R)) 0 (e.inv.hom 1)
  have hi := ConcreteCategory.congr_hom
    (HomologicalComplex.congr_hom (ρ_ (unitComplex (R := R))).inv_hom_id 0) (e.inv.hom 1)
  simp only [HomologicalComplex.comp_f, HomologicalComplex.id_f,
    ModuleCat.comp_apply, ModuleCat.id_apply] at hi
  rw [he] at hi
  obtain ⟨r, rfl⟩ := (show Function.Surjective e.inv.hom from
    (ConcreteCategory.bijective_of_isIso e.inv).surjective) x
  have hr : e.inv.hom r = r • e.inv.hom 1 := by
    simpa only [smul_eq_mul, mul_one] using (e.inv.hom.map_smul r (1 : ULift.{v} R))
  rw [hr, TensorProduct.tmul_smul, map_smul]
  rw [map_smul]
  change r • (ρ_ (unitComplex (R := R))).hom.f 0
    ((ιTensorObj (unitComplex (R := R)) (unitComplex (R := R)) 0 0 0 _).hom
      (e.inv.hom 1 ⊗ₜ[ULift.{v} R] e.inv.hom 1)) = _
  rw [hi]

omit [HasDerivedCategory.{w} (ModuleCat.{max u v} (ULift.{v} R))] in
private theorem bidualityComplex_apply
    (P : CochainComplex (ModuleCat.{max u v} (ULift.{v} R)) ℤ)
    (n : ℤ) (x : P.X n) (ψ : Cochain P (unitComplex (R := R)) (-n)) :
    ((((bidualityComplex P).f n).hom x).v (-n) 0 (by lia)).hom ψ =
      n.negOnePow • (ψ.v n 0 (by lia)).hom x := by
  let S := ULift.{v} R
  let U := unitComplex (R := R)
  let e := singleObjXSelf (ComplexShape.up ℤ) 0 (ModuleCat.of S S)
  let one : U.X 0 := e.inv.hom 1
  let φ : Cochain U U 0 := ((unitToEndComplex (R := R)).f 0).hom one
  change ((((chainEvaluation P U U).f n).hom
    (((unitToEndComplex (R := R) ▷ P).f n).hom ((λ_ P).inv.f n x))).v
      (-n) 0 (by lia)).hom ψ = _
  rw [leftUnitor_inv_f_apply]
  have ht := CochainComplex.ιTensorObj_whiskerRight (K := U) (L := HomComplexR S U U)
    (unitToEndComplex (R := R)) P 0 n n (zero_add n)
  have ht' := ConcreteCategory.congr_hom ht (one ⊗ₜ[S] x)
  simp only [ModuleCat.comp_apply] at ht'
  change ((((chainEvaluation P U U).f n).hom
    (((unitToEndComplex (R := R) ▷ P).f n).hom
      ((ιTensorObj U P 0 n n (zero_add n)).hom (one ⊗ₜ[S] x)))).v (-n) 0 _).hom ψ = _
  erw [ht']
  refine Eq.trans (chainEvaluation_tmul P U U 0 n n (-n) 0 0
    (zero_add n) (by lia) (by lia) (by lia) φ x ψ) ?_
  simp only [neg_zero, zero_mul, add_zero]
  exact congrArg (fun y : U.X 0 ↦ (n.negOnePow : ℤˣ) • y)
    (unitToEndComplex_apply ((ψ.v n 0 (by lia)).hom x))

/-- The symmetry of complexes on elements: `x ⊗ y ↦ (-1)^{pq} y ⊗ x`. -/
theorem complexSwap_apply
    {S : Type u} [CommRing S] (P E : CochainComplex (ModuleCat S) ℤ)
    (p q n : ℤ) (h : p + q = n) (x : P.X p) (y : E.X q) :
    (Model.complexSwap S P E).hom.f n
      ((ιTensorObj P E p q n h).hom (x ⊗ₜ[S] y)) =
      (p * q).negOnePow •
        (ιTensorObj E P q p n (by lia)).hom (y ⊗ₜ[S] x) :=
  ConcreteCategory.congr_hom (Koszul.koszulSymmetric_braiding_ιTensorObj S P E p q n h) (x ⊗ₜ[S] y)

omit [HasDerivedCategory.{w} (ModuleCat.{max u v} (ULift.{v} R))] in
private theorem uncurryComplex_bidualityComplex
    (P : CochainComplex (ModuleCat.{max u v} (ULift.{v} R)) ℤ) :
    uncurryComplex (bidualityComplex P) =
      (Model.complexSwap (ULift.{v} R) P
        (HomComplexR (ULift.{v} R) P (unitComplex (R := R)))).hom ≫
          uncurryComplex (𝟙 (HomComplexR (ULift.{v} R) P (unitComplex (R := R)))) := by
  apply HomologicalComplex.Hom.ext
  funext n
  by_cases hn : n = 0
  · subst n
    apply HomologicalComplex.mapBifunctor.hom_ext
    intro p q hpq
    have hq : q = -p := by change p + q = 0 at hpq; lia
    subst q
    apply ModuleCat.hom_ext
    apply TensorProduct.ext
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro ψ
    change (uncurryComplex (bidualityComplex P)).f 0
      ((ιTensorObj P _ p (-p) 0 _).hom (x ⊗ₜ[ULift.{v} R] ψ)) = _
    rw [uncurryComplex_apply, bidualityComplex_apply]
    change _ = (uncurryComplex (𝟙 _)).f 0
      ((Model.complexSwap (ULift.{v} R) P _).hom.f 0
        ((ιTensorObj P _ p (-p) 0 _).hom (x ⊗ₜ[ULift.{v} R] ψ)))
    rw [complexSwap_apply]
    simp only [Units.smul_def, map_zsmul]
    rw [uncurryComplex_apply]
    simp only [HomologicalComplex.id_f, ModuleCat.id_apply, mul_neg, Int.negOnePow_neg,
      Int.negOnePow_mul_self]
  · exact (isZero_single_obj_X (ComplexShape.up ℤ) 0
      (ModuleCat.of (ULift.{v} R) (ULift.{v} R)) n hn).eq_of_tgt _ _

omit [HasDerivedCategory.{w} (ModuleCat.{max u v} (ULift.{v} R))] in
private theorem bidualityComplex_isIso
    (P : CochainComplex (ModuleCat.{max u v} (ULift.{v} R)) ℤ)
    [∀ n, Module.Finite (ULift.{v} R) (P.X n)]
    [∀ n, Module.Projective (ULift.{v} R) (P.X n)] :
    IsIso (bidualityComplex P) := by
  have hn (n : ℤ) : IsIso ((bidualityComplex P).f n) := by
    let S := ULift.{v} R
    let E := HomComplexR S P (unitComplex (R := R))
    let eP : Cochain P (𝟙_ _) (-n) ≃ₗ[S] Module.Dual S (P.X n) :=
      cochainSingleEquiv P (ModuleCat.of S S) (add_neg_cancel n)
    let eE : Cochain E (𝟙_ _) n ≃ₗ[S] Module.Dual S (E.X (-n)) :=
      cochainSingleEquiv E (ModuleCat.of S S) (neg_add_cancel n)
    have heP (z : Cochain P (𝟙_ _) (-n)) (x : P.X n) : eP z x =
        (singleObjXSelf (ComplexShape.up ℤ) 0 (ModuleCat.of S S)).hom.hom
          ((z.v n (0 : ℤ) (add_neg_cancel n)).hom x) := rfl
    have heE (z : Cochain E (𝟙_ _) n) (x : E.X (-n)) : eE z x =
        (singleObjXSelf (ComplexShape.up ℤ) 0 (ModuleCat.of S S)).hom.hom
          ((z.v (-n) (0 : ℤ) (neg_add_cancel n)).hom x) := rfl
    let e := (Module.evalEquiv S (P.X n)).trans eP.dualMap
    have hh : (fun x : P.X n ↦ eE (((bidualityComplex P).f n).hom x)) =
        fun x ↦ n.negOnePow • e x := by
      refine funext fun x ↦ LinearMap.ext fun ψ ↦ ?_
      rw [heE, bidualityComplex_apply]
      simp only [Units.smul_def, map_zsmul]
      change (n.negOnePow : ℤ) •
        (singleObjXSelf (ComplexShape.up ℤ) 0 (ModuleCat.of S S)).hom.hom
          ((ψ.v n 0 _).hom x) = (n.negOnePow : ℤ) • (eP ψ) x
      exact congrArg ((n.negOnePow : ℤ) • ·) (heP ψ x).symm
    have hb := (MulAction.toPerm (β := Module.Dual S (E.X (-n))) n.negOnePow).bijective.comp
      e.bijective
    change Function.Bijective (fun x ↦ n.negOnePow • e x) at hb
    rw [← hh] at hb
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    exact (Function.Bijective.of_comp_iff' eE.bijective _).mp hb
  exact HomologicalComplex.Hom.isIso_of_components _

private theorem biduality_isIso_of_isBounded
    (P : CochainComplex (ModuleCat.{max u v} (ULift.{v} R)) ℤ) (a b : ℤ)
    [P.IsStrictlyGE a] [P.IsStrictlyLE b]
    [∀ n, Module.Finite (ULift.{v} R) (P.X n)] [∀ n, Module.Projective (ULift.{v} R) (P.X n)] :
    IsIso (biduality (DerivedCategory.Q.obj P)) := by
  let E := HomComplexR (ULift.{v} R) P (unitComplex (R := R))
  have := (homComplex_unit_bounded P a b).2
  have (n : ℤ) : Module.Projective (ULift.{v} R) (E.X n) :=
    (homComplex_unit_finite_projective P n).2
  have h := biduality_model_of_uncurry P (unitComplex (R := R)) b (-a)
    (CochainComplex.KFlat.kFlat_of_flat P b) (CochainComplex.KFlat.kFlat_of_flat E (-a))
    (bidualityComplex P) (uncurryComplex_bidualityComplex P)
  have := bidualityComplex_isIso P
  let D := derivedHomData (R := R)
  let p := projectiveHomComparisonULift (R := R)
  let α := D.hom.mapIso
    ((p.iso P (unitComplex (R := R)) b).op.prod (Iso.refl (unitObject (R := R))))
  change DerivedCategory.Q.map (bidualityComplex P) ≫
    (p.iso E (unitComplex (R := R)) (-a)).inv ≫ α.hom = biduality (DerivedCategory.Q.obj P) at h
  rw [← h]
  infer_instance

/-- **Stacks 07VI, biduality.**  If `K` is perfect, then `K ⟶ (Kᵛ)ᵛ` is an isomorphism. -/
theorem biduality_isIso (K : DerivedCategory (ModuleCat.{max u v} (ULift.{v} R)))
    (hK : IsPerfect K) : IsIso (biduality K) := by
  obtain ⟨P, a, b, _, _, _, _, ⟨i⟩⟩ := hK
  have := biduality_isIso_of_isBounded P a b
  let D := derivedHomData (R := R)
  let α := D.hom.mapIso ((D.hom.mapIso (i.op.prod (Iso.refl (unitObject (R := R))))).op.prod
    (Iso.refl (unitObject (R := R))))
  have h : i.hom ≫ biduality (DerivedCategory.Q.obj P) = biduality K ≫ α.hom :=
    biduality_natural i.hom
  have : IsIso (biduality K ≫ α.hom) := h ▸ inferInstance
  exact IsIso.of_isIso_comp_right _ α.hom

end DCAG.Perfect
