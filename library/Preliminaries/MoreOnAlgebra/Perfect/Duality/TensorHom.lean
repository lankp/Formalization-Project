/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/Perfect/Duality/TensorHom.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Preliminaries.MoreOnAlgebra.Perfect.Duality.Biduality
import Preliminaries.Tags.StacksAttribute

/-!
# Duality for perfect complexes

Let `A` be a commutative ring and let `K` be a perfect object of `D(A)`.  Its dual `Kᵛ` is perfect,
and the morphisms `K ⟶ (Kᵛ)ᵛ` and `L ⊗^L Kᵛ ⟶ RHom(K, L)` are isomorphisms.

A bounded complex `P` of finite projective modules represents `K`, and a K-flat complex represents
`L`.  There the second morphism comes from the morphism `L ⊗ Hom^•(P, A) ⟶ Hom^•(P, L)` of
complexes. This is an isomorphism, because `P` has a left dual ([Stacks 0FNK]): both sides are right
adjoint to the tensor product with `P`.

## Main definitions

* `DCAG.Perfect.PerfectDerivedDuality`: the statements of [Stacks 07VI] for one object `K`.

## Main results

* `DCAG.Perfect.isPerfect_derivedDual_and_naturalIsos`: they hold for `K` perfect.

## References

* [Stacks Project, Tag 07VI](https://stacks.math.columbia.edu/tag/07VI)
* [Stacks Project, Tag 0A66](https://stacks.math.columbia.edu/tag/0A66)
* [Stacks Project, Tag 0FNK](https://stacks.math.columbia.edu/tag/0FNK)
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory CochainComplex CochainComplex.HomComplex
  HomologicalComplex

universe u v w

namespace DCAG.Perfect

open DCAG.DerivedHom DCAG.HomComplex DCAG.HomComplex.MonoidalClosed

variable {R : Type u} [CommRing R]
  [HasDerivedCategory.{w} (ModuleCat.{max u v} (ULift.{v} R))]

/-- The morphism `L ⊗ Hom^•(P, A) ⟶ Hom^•(P, L)` of complexes. -/
private def tensorHomComplex
    (P L : CochainComplex (ModuleCat.{max u v} (ULift.{v} R)) ℤ) :
    L ⊗ CochainComplex.HomComplexR (ULift.{v} R) P (unitComplex (R := R)) ⟶
      CochainComplex.HomComplexR (ULift.{v} R) P L :=
  TensorHomComparison.theta L (unitComplex (R := R)) P ≫
    TensorHomMap.map P P (L ⊗ unitComplex (R := R)) L (𝟙 P) (ρ_ L).hom

private theorem homEquiv_tensorDualHom
    (K L : DerivedCategory (ModuleCat.{max u v} (ULift.{v} R))) :
    (derivedHomData (R := R)).homEquiv _ K L (tensorDualHom K L) =
      ((derivedHomData (R := R)).tensorAssoc L (derivedDual K) K).hom ≫
        (derivedHomData (R := R)).tensor.map (𝟙 L,
          (derivedHomData (R := R)).evaluation K (unitObject (R := R))) ≫
          ((derivedHomData (R := R)).tensorSwap L (unitObject (R := R))).hom ≫
            ((derivedHomData (R := R)).tensorUnitLeft L).hom :=
  AddEquiv.apply_symm_apply _ _

private theorem tensorHom_natural
    (K : DerivedCategory (ModuleCat.{max u v} (ULift.{v} R)))
    {L L' : DerivedCategory (ModuleCat.{max u v} (ULift.{v} R))} (f : L ⟶ L') :
    (derivedHomData (R := R)).tensor.map (f, 𝟙 (derivedDual K)) ≫ tensorDualHom K L' =
      tensorDualHom K L ≫ (derivedHomData (R := R)).hom.map (𝟙 (Opposite.op K), f) := by
  apply ((derivedHomData (R := R)).homEquiv _ K L').injective
  rw [(derivedHomData (R := R)).homEquiv_naturality_left,
    (derivedHomData (R := R)).homEquiv_naturality_right,
    homEquiv_tensorDualHom, homEquiv_tensorDualHom]
  rw [DerivedHomAdjunction.tensorAssoc_naturality_assoc, DerivedHomAdjunction.tensor_map_id]
  simp only [Category.assoc, DerivedHomAdjunction.tensor_map_comp_assoc, Category.id_comp,
    Category.comp_id]
  have h := DerivedHomAdjunction.tensor_map_comp (derivedHomData (R := R)).toDerivedHomAdjunction
    (𝟙 L) ((derivedHomData (R := R)).evaluation K (unitObject (R := R))) f
    (𝟙 (unitObject (R := R)))
  simp only [Category.id_comp, Category.comp_id] at h
  rw [← h]
  simp only [Category.assoc]
  rw [DerivedHomAdjunction.tensorSwap_naturality_assoc, DerivedHomData.tensorUnitLeft_naturality]

private theorem isPerfect_derivedDual (K : DerivedCategory (ModuleCat.{max u v} (ULift.{v} R)))
    (hK : IsPerfect K) : IsPerfect (derivedDual K) := by
  obtain ⟨P, a, b, _, _, _, _, ⟨i⟩⟩ := hK
  obtain ⟨hEa, hEb⟩ := homComplex_unit_bounded P a b
  exact ⟨HomComplexR (ULift.{v} R) P (unitComplex (R := R)), -b, -a, hEa, hEb,
    fun n ↦ (homComplex_unit_finite_projective P n).1,
    fun n ↦ (homComplex_unit_finite_projective P n).2,
    ⟨(derivedHomData (R := R)).hom.mapIso (i.symm.op.prod (Iso.refl (unitObject (R := R)))) ≪≫
      (projectiveHomComparisonULift (R := R)).iso P (unitComplex (R := R)) b⟩⟩

section ModelComparison

variable {S : Type u} [CommRing S]

private theorem tensorHomEquiv_eq_uncurry
    (A P M : CochainComplex (ModuleCat S) ℤ) (f : A ⟶ HomComplexR S P M) :
    MonoidalClosed.tensorHomEquiv A P M f = uncurryComplex f := rfl

end ModelComparison

private theorem tensorHom_natural_left
    {K K' : DerivedCategory (ModuleCat.{max u v} (ULift.{v} R))} (f : K ⟶ K')
    (L : DerivedCategory (ModuleCat.{max u v} (ULift.{v} R))) :
    let D := derivedHomData (R := R)
    D.tensor.map (𝟙 L, D.hom.map (f.op, 𝟙 (unitObject (R := R)))) ≫ tensorDualHom K L =
      tensorDualHom K' L ≫ D.hom.map (f.op, 𝟙 L) := by
  dsimp only
  apply ((derivedHomData (R := R)).homEquiv _ K L).injective
  rw [(derivedHomData (R := R)).homEquiv_naturality_left,
    (derivedHomData (R := R)).homEquiv_dinaturality, homEquiv_tensorDualHom,
    homEquiv_tensorDualHom]
  rw [DerivedHomAdjunction.tensorAssoc_naturality_assoc]
  have ha := (derivedHomData (R := R)).tensorAssoc_naturality (𝟙 L) (𝟙 (derivedDual K')) f
  rw [DerivedHomAdjunction.tensor_map_id] at ha
  rw [reassoc_of% ha]
  simp only [DerivedHomAdjunction.tensor_map_comp_assoc, Category.id_comp]
  rw [DerivedHomAdjunction.evaluation_naturality_left]

omit [HasDerivedCategory.{w} (ModuleCat.{max u v} (ULift.{v} R))] in
private theorem tensorHomComplex_apply
    (P L : CochainComplex (ModuleCat.{max u v} (ULift.{v} R)) ℤ)
    (n p q : ℤ) (hpq : p + q = n) (x : L.X p)
    (φ : Cochain P (unitComplex (R := R)) q)
    (a b : ℤ) (hab : a + n = b) (m : P.X a) :
    ((((tensorHomComplex P L).f n).hom
      ((ιTensorObj L (HomComplexR (ULift.{v} R) P (unitComplex (R := R)))
        p q n hpq).hom (x ⊗ₜ[ULift.{v} R] φ))).v a b hab).hom m =
      (ρ_ L).hom.f b ((ιTensorObj L (unitComplex (R := R))
        p (b - p) b (by lia)).hom
          (x ⊗ₜ[ULift.{v} R] (φ.v a (b-p) (by lia)).hom m)) := by
  change ((TensorHomMap.mapDeg P P (L ⊗ unitComplex (R := R)) L
    (𝟙 P) (ρ_ L).hom n
      (((TensorHomComparison.theta L (unitComplex (R := R)) P).f n).hom
        ((ιTensorObj L (HomComplexR (ULift.{v} R) P (unitComplex (R := R)))
          p q n hpq).hom (x ⊗ₜ[ULift.{v} R] φ)))).v a b hab).hom m = _
  exact (congrArg (fun k ↦ (ModuleCat.Hom.hom k) m) (TensorHomMap.mapDeg_v ..)).trans
    (congrArg ((ρ_ L).hom.f b)
      (TensorHomComparison.theta_apply L (unitComplex (R := R)) P n p q hpq x φ a b hab m))

private theorem uncurry_tensorHomComplex_aux {R : Type u} [CommRing R]
    {P L : CochainComplex (ModuleCat.{max u v} (ULift.{v} R)) ℤ} {n p q r : ℤ} (h : p + q + r = n)
    {z : ↑(L.X p ⊗ (HomComplexR (ULift.{v, u} R) P unitComplex).X q)} {m : ↑(P.X r)} :
    let E := HomComplexR (ULift.{v} R) P (unitComplex (R := R))
    (ModuleCat.Hom.hom
          ((GradedObject.Monoidal.ιTensorObj L.X E.X p q (p + q) rfl ▷ P.X r ≫
              GradedObject.Monoidal.ιTensorObj (GradedObject.Monoidal.tensorObj L.X E.X) P.X
                (p + q) r n
                h) ≫
            (uncurryComplex (tensorHomComplex P L)).f n))
        (z ⊗ₜ[ULift.{v, u} R] m) =
      (ModuleCat.Hom.hom
          ((α_ (L.X p) (E.X q) (P.X r)).hom ≫
            (L.X p ◁ GradedObject.Monoidal.ιTensorObj E.X P.X q r (q + r) rfl ≫
                GradedObject.Monoidal.ιTensorObj L.X (GradedObject.Monoidal.tensorObj E.X P.X) p
                  (q + r) n
                  ((add_assoc p q r).symm.trans h)) ≫
              (L ◁ uncurryComplex (𝟙 E)).f n ≫ (ρ_ L).hom.f n))
        (z ⊗ₜ[ULift.{v, u} R] m) := by
  intro E
  induction z using TensorProduct.inductionOn with
  | add z z' hz hz' => simpa only [TensorProduct.add_tmul, map_add] using congrArg₂ (· + ·) hz hz'
  | tmul x φ =>
    change (uncurryComplex (tensorHomComplex P L)).f n ((ιTensorObj (L ⊗ E) P (p+q) r n h).hom
        ((ιTensorObj L E p q (p+q) rfl).hom (x ⊗ₜ[ULift.{v} R] φ)
          ⊗ₜ[ULift.{v} R] m)) = _
    refine (uncurryComplex_apply ..).trans
      ((tensorHomComplex_apply P L _ p q _ x φ _ _ _ m).trans ?_)
    have hw := ConcreteCategory.congr_hom
      (CochainComplex.ιTensorObj_whiskerLeft L (L := E ⊗ P) (M := unitComplex (R := R))
        (uncurryComplex (𝟙 E)) p (q+r) n (by lia))
      (x ⊗ₜ[ULift.{v} R]
        (ιTensorObj E P q r (q+r) rfl).hom (φ ⊗ₜ[ULift.{v} R] m))
    simp only [ModuleCat.comp_apply, ModuleCat.MonoidalCategory.whiskerLeft_apply] at hw
    change _ = (ρ_ L).hom.f n
      ((L ◁ uncurryComplex (𝟙 E)).f n
        ((ιTensorObj L (E ⊗ P) p (q+r) n (by lia)).hom
          (x ⊗ₜ[ULift.{v} R]
            (ιTensorObj E P q r (q+r) rfl).hom (φ ⊗ₜ[ULift.{v} R] m))))
    refine Eq.trans ?_ (congrArg (fun z ↦ (ρ_ L).hom.f n z) hw).symm
    rw [uncurryComplex_apply]
    have hv (s : ℤ) (hs : p + s = n) (hrs : r + q = s) :
        (ρ_ L).hom.f n ((ιTensorObj L (unitComplex (R := R)) p s n hs).hom
          (x ⊗ₜ[ULift.{v} R] (φ.v r s hrs).hom m)) =
        (ρ_ L).hom.f n ((ιTensorObj L (unitComplex (R := R)) p (q+r) n
          (by lia)).hom (x ⊗ₜ[ULift.{v} R] (φ.v r (q+r) (by lia)).hom m)) := by
      obtain rfl : s = q + r := by lia
      rfl
    exact hv (n-p) (by lia) (by lia)

omit [HasDerivedCategory.{w} (ModuleCat.{max u v} (ULift.{v} R))] in
private theorem uncurry_tensorHomComplex
    (P L : CochainComplex (ModuleCat.{max u v} (ULift.{v} R)) ℤ) :
    let E := HomComplexR (ULift.{v} R) P (unitComplex (R := R))
    uncurryComplex (tensorHomComplex P L) =
      (α_ L E P).hom ≫ (L ◁ uncurryComplex (𝟙 E)) ≫ (ρ_ L).hom := by
  intro E
  apply HomologicalComplex.hom_ext
  intro n
  apply GradedObject.Monoidal.tensorObj₃'_ext
  intro p q r h
  have ha := GradedObject.Monoidal.ιTensorObj₃'_associator_hom
    L.X E.X P.X p q r n h
  change GradedObject.Monoidal.ιTensorObj₃' L.X E.X P.X p q r n h ≫
    (α_ L E P).hom.f n = (α_ (L.X p) (E.X q) (P.X r)).hom ≫
      GradedObject.Monoidal.ιTensorObj₃ L.X E.X P.X p q r n h at ha
  change _ = GradedObject.Monoidal.ιTensorObj₃' L.X E.X P.X p q r n h ≫
    (α_ L E P).hom.f n ≫ (L ◁ uncurryComplex (𝟙 E)).f n ≫ (ρ_ L).hom.f n
  refine Eq.trans ?_ ((Category.assoc _ _ _).symm.trans
    ((ha =≫ _).trans (Category.assoc _ _ _))).symm
  rw [GradedObject.Monoidal.ιTensorObj₃_eq L.X E.X P.X p q r n h (q+r) rfl,
    GradedObject.Monoidal.ιTensorObj₃'_eq L.X E.X P.X p q r n h (p+q) rfl]
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro z m
  exact uncurry_tensorHomComplex_aux h

private theorem tensorHomComplex_isIso_of_exactPairing_aux {R : Type u} [CommRing R]
    {P N : CochainComplex (ModuleCat.{max u v} (ULift.{v} R)) ℤ} [ExactPairing P N]
    {X : CochainComplex (ModuleCat.{max u v} (ULift.{v} R)) ℤ} :
    let a := tensorRightAdjunction P N
    let b := CochainComplex.LeftDual.tensorHomAdjunction P
    let e := a.rightAdjointUniq b
    uncurryComplex (e.hom.app X) = (α_ X N P).hom ≫ X ◁ ε_ P N ≫ (ρ_ X).hom := by
  intro a b e
  have h := Adjunction.homEquiv_symm_rightAdjointUniq_hom_app a b X
  change ((CochainComplex.LeftDual.tensorHomAdjunction P).homEquiv (X ⊗ N) X).symm
    (e.hom.app X) = a.counit.app X at h
  rw [CochainComplex.LeftDual.tensorHomAdjunction, Adjunction.mkOfHomEquiv_homEquiv] at h
  change uncurryComplex (e.hom.app X) = a.counit.app X at h
  rw [h]
  change (𝟙 (X ⊗ N) ▷ P) ≫ _ = _
  rw [id_whiskerRight]
  simp [Category.id_comp]

omit [HasDerivedCategory.{w} (ModuleCat.{max u v} (ULift.{v} R))] in
private theorem tensorHomComplex_isIso_of_exactPairing
    (P N L : CochainComplex (ModuleCat.{max u v} (ULift.{v} R)) ℤ)
    [ExactPairing P N] : IsIso (tensorHomComplex P L) := by
  let a := tensorRightAdjunction P N
  let b := CochainComplex.LeftDual.tensorHomAdjunction P
  let e := a.rightAdjointUniq b
  let E := HomComplexR (ULift.{v} R) P (unitComplex (R := R))
  let i : N ≅ E := (λ_ N).symm ≪≫ e.app (unitComplex (R := R))
  have he (X : CochainComplex (ModuleCat.{max u v} (ULift.{v} R)) ℤ) :
      uncurryComplex (e.hom.app X) =
        (α_ X N P).hom ≫ (X ◁ ε_ P N) ≫ (ρ_ X).hom := tensorHomComplex_isIso_of_exactPairing_aux
  have hn {A B M : CochainComplex (ModuleCat.{max u v} (ULift.{v} R)) ℤ}
      (f : A ⟶ B) (g : B ⟶ HomComplexR (ULift.{v} R) P M) :
      uncurryComplex (f ≫ g) = (f ▷ P) ≫ uncurryComplex g := by
    simpa only [tensorHomEquiv_eq_uncurry] using tensorHomEquiv_naturality_left f g
  have hi : (i.hom ▷ P) ≫ uncurryComplex (𝟙 E) = ε_ P N := by
    rw [← hn, Category.comp_id]
    change uncurryComplex ((λ_ N).inv ≫ e.hom.app (unitComplex (R := R))) = _
    exact (hn _ _).trans ((_ ≫= he _).trans (by monoidal))
  have hf : (L ◁ i.hom) ≫ tensorHomComplex P L = e.hom.app L := by
    apply (tensorHomEquiv (L ⊗ N) P L).injective
    simp only [tensorHomEquiv_eq_uncurry]
    refine ((hn _ _).trans (_ ≫= uncurry_tensorHomComplex P L)).trans (Eq.trans ?_ (he L).symm)
    rw [associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc, hi]
  have hf' : (L ◁ i.inv) ≫ e.hom.app L = tensorHomComplex P L :=
    (_ ≫= hf.symm).trans ((whiskerLeftIso L i).inv_hom_id_assoc _)
  exact hf' ▸ IsIso.comp_isIso' (inferInstance : IsIso (L ◁ i.inv))
    (inferInstance : IsIso (e.hom.app L))

omit [HasDerivedCategory.{w} (ModuleCat.{max u v} (ULift.{v} R))] in
private theorem tensorHomComplex_isIso
    (P L : CochainComplex (ModuleCat.{max u v} (ULift.{v} R)) ℤ)
    (lower upper : ℤ) [P.IsStrictlyGE lower] [P.IsStrictlyLE upper]
    [∀ n, Module.Finite (ULift.{v} R) (P.X n)]
    [∀ n, Module.Projective (ULift.{v} R) (P.X n)] :
    IsIso (tensorHomComplex P L) := by
  obtain ⟨N, pairing, _⟩ :=
    (CochainComplex.LeftDual.exactPairing_iff_bounded_finiteProjective (ULift.{v} R)).2 P
      ⟨lower, upper, inferInstance, inferInstance⟩ (fun _ ↦ ⟨inferInstance, inferInstance⟩)
  let := pairing
  exact tensorHomComplex_isIso_of_exactPairing P N L

private theorem tensorUnitRight_comparison
    (L : CochainComplex (ModuleCat.{max u v} (ULift.{v} R)) ℤ) (hL : L.KFlat) :
    let D := derivedHomData (R := R)
    (D.tensorSwap (DerivedCategory.Q.obj L) (unitObject (R := R))).hom ≫
      (D.tensorUnitLeft (DerivedCategory.Q.obj L)).hom =
        (D.tensorIso L (unitComplex (R := R))
          DerivedHomData.unit_kFlat).hom ≫ DerivedCategory.Q.map (ρ_ L).hom := by
  intro D
  rw [← D.tensorUnitLeft_comparison L hL, ← Category.assoc]
  have h := D.tensorSwap_comparison L (unitComplex (R := R)) hL
    DerivedHomData.unit_kFlat
  change (D.tensorSwap (DerivedCategory.Q.obj L) (unitObject (R := R))).hom ≫
    (D.tensorIso (unitComplex (R := R)) L hL).hom =
      (D.tensorIso L (unitComplex (R := R)) DerivedHomData.unit_kFlat).hom ≫
        DerivedCategory.Q.map
          (Model.complexSwap (ULift.{v} R) L (unitComplex (R := R))).hom at h
  rw [h, Category.assoc, ← Functor.map_comp]
  congr 2
  let := CochainComplex.Koszul.koszulSymmetric (ULift.{v} R)
  exact braiding_leftUnitor L

private theorem evaluation_projective_model
    (P : CochainComplex (ModuleCat.{max u v} (ULift.{v} R)) ℤ)
    (b : ℤ) [P.IsStrictlyLE b]
    [∀ n, Module.Projective (ULift.{v} R) (P.X n)]
    (hP : P.KFlat) :
    let E := HomComplexR (ULift.{v} R) P (unitComplex (R := R))
    let D := derivedHomData (R := R)
    let p := projectiveHomComparisonULift (R := R)
    D.tensor.map ((p.iso P (unitComplex (R := R)) b).hom,
        𝟙 (DerivedCategory.Q.obj P)) ≫
      (D.tensorIso E P hP).hom ≫
      DerivedCategory.Q.map (uncurryComplex (𝟙 E)) =
        D.evaluation (DerivedCategory.Q.obj P) (unitObject (R := R)) := by
  intro E D p
  have h := homEquiv_uncurryComplex E P (unitComplex (R := R))
    b hP (𝟙 E)
  dsimp only at h
  rw [CategoryTheory.Functor.map_id, Category.id_comp] at h
  rw [← h, ← D.homEquiv_naturality_left]
  change D.homEquiv _ _ _
      ((p.iso P (unitComplex (R := R)) b).hom ≫
        (p.iso P (unitComplex (R := R)) b).inv) =
    D.homEquiv _ _ _ (𝟙 _)
  rw [Iso.hom_inv_id]

private theorem tensorHom_projective_model_flat
    (P L : CochainComplex (ModuleCat.{max u v} (ULift.{v} R)) ℤ)
    (b : ℤ) [P.IsStrictlyLE b]
    [∀ n, Module.Projective (ULift.{v} R) (P.X n)]
    (hP : P.KFlat) (hL : L.KFlat)
    (hE : (HomComplexR (ULift.{v} R) P (unitComplex (R := R))).KFlat) :
    let E := HomComplexR (ULift.{v} R) P (unitComplex (R := R))
    let D := derivedHomData (R := R)
    let p := projectiveHomComparisonULift (R := R)
    D.tensor.map (𝟙 (DerivedCategory.Q.obj L),
        (p.iso P (unitComplex (R := R)) b).hom) ≫
      (D.tensorIso L E hE).hom ≫
      DerivedCategory.Q.map (tensorHomComplex P L) ≫
      (p.iso P L b).inv =
        tensorDualHom (DerivedCategory.Q.obj P) (DerivedCategory.Q.obj L) := by
  intro E D p
  have hEP : (E ⊗ P).KFlat := by
    intro acyclic acyclicProof
    exact HomologicalComplex.Acyclic.of_iso (α_ acyclic E P)
      (hP (acyclic ⊗ E) (hE acyclic acyclicProof))
  have ha := derivedHomAdjunction_tensorAssoc_comparison L E P hL hE hP hEP
  have hn := D.tensorIso_naturality (𝟙 L) (uncurryComplex (𝟙 E)) hEP DerivedHomData.unit_kFlat
  simp only [CategoryTheory.Functor.map_id, id_tensorHom] at hn
  apply (D.homEquiv _ _ _).injective
  rw [D.homEquiv_naturality_left, D.homEquiv_naturality_left,
    homEquiv_uncurryComplex (L ⊗ E) P L b hP,
    uncurry_tensorHomComplex, Functor.map_comp, Functor.map_comp]
  simp only [tensorDualHom, D, AddEquiv.apply_symm_apply]
  rw [← reassoc_of% ha, D.tensorAssoc_naturality_assoc, ← reassoc_of% hn,
    ← tensorUnitRight_comparison L hL]
  congr 1
  rw [← Category.assoc, ← Category.assoc, D.tensor_map_comp, D.tensor_map_comp]
  have he := evaluation_projective_model P b hP
  dsimp only at he
  simpa only [D, p, E, Category.assoc, Category.id_comp] using
    congrArg (fun (morphism : D.tensor.obj
      (derivedDual (DerivedCategory.Q.obj P), DerivedCategory.Q.obj P) ⟶
      unitObject (R := R)) ↦ D.tensor.map
      (show (DerivedCategory.Q.obj L, D.tensor.obj (derivedDual (DerivedCategory.Q.obj P),
          DerivedCategory.Q.obj P)) ⟶
        (DerivedCategory.Q.obj L, unitObject (R := R)) from
        (𝟙 (DerivedCategory.Q.obj L), morphism)) ≫
      (D.tensorSwap (DerivedCategory.Q.obj L) (unitObject (R := R))).hom ≫
      (D.tensorUnitLeft (DerivedCategory.Q.obj L)).hom)
      he

private theorem tensorHom_isIso_of_isBounded
    (P L : CochainComplex (ModuleCat.{max u v} (ULift.{v} R)) ℤ) (a b : ℤ)
    [P.IsStrictlyGE a] [P.IsStrictlyLE b]
    [∀ n, Module.Finite (ULift.{v} R) (P.X n)] [∀ n, Module.Projective (ULift.{v} R) (P.X n)]
    (hL : L.KFlat) :
    IsIso (tensorDualHom (DerivedCategory.Q.obj P) (DerivedCategory.Q.obj L)) := by
  let E := HomComplexR (ULift.{v} R) P (unitComplex (R := R))
  have := (homComplex_unit_bounded P a b).2
  have (n : ℤ) : Module.Projective (ULift.{v} R) (E.X n) :=
    (homComplex_unit_finite_projective P n).2
  have := tensorHomComplex_isIso P L a b
  let D := derivedHomData (R := R)
  let p := projectiveHomComparisonULift (R := R)
  let α := D.tensor.mapIso
    ((Iso.refl (DerivedCategory.Q.obj L)).prod (p.iso P (unitComplex (R := R)) b))
  have hE : E.KFlat := CochainComplex.KFlat.kFlat_of_flat E (-a)
  have h : α.hom ≫ (D.tensorIso L E hE).hom ≫ DerivedCategory.Q.map (tensorHomComplex P L) ≫
      (p.iso P L b).inv = tensorDualHom (DerivedCategory.Q.obj P) (DerivedCategory.Q.obj L) :=
    tensorHom_projective_model_flat P L b (CochainComplex.KFlat.kFlat_of_flat P b) hL hE
  rw [← h]
  infer_instance

private theorem tensorHom_isIso (K X : DerivedCategory (ModuleCat.{max u v} (ULift.{v} R)))
    (hK : IsPerfect K) : IsIso (tensorDualHom K X) := by
  obtain ⟨P, a, b, _, _, _, _, ⟨i⟩⟩ := hK
  obtain ⟨L, f, hL, _, _, _⟩ := CochainComplex.KFlat.exists_kFlat_resolution.{max u v, max u v}
    (DerivedCategory.Q.objPreimage X)
  let j := asIso (DerivedCategory.Q.map f) ≪≫ DerivedCategory.Q.objObjPreimageIso X
  have := tensorHom_isIso_of_isBounded P L a b hL
  let D := derivedHomData (R := R)
  have hi : IsIso (tensorDualHom K (DerivedCategory.Q.obj L)) := by
    let α := D.tensor.mapIso ((Iso.refl (DerivedCategory.Q.obj L)).prod
      (D.hom.mapIso (i.op.prod (Iso.refl (unitObject (R := R))))))
    let β := D.hom.mapIso (i.op.prod (Iso.refl (DerivedCategory.Q.obj L)))
    have h : α.hom ≫ tensorDualHom K (DerivedCategory.Q.obj L) =
        tensorDualHom (DerivedCategory.Q.obj P) (DerivedCategory.Q.obj L) ≫ β.hom :=
      tensorHom_natural_left i.hom (DerivedCategory.Q.obj L)
    have : IsIso (α.hom ≫ tensorDualHom K (DerivedCategory.Q.obj L)) := h ▸ inferInstance
    exact IsIso.of_isIso_comp_left α.hom _
  let α := D.tensor.mapIso (j.prod (Iso.refl (derivedDual K)))
  let β := D.hom.mapIso ((Iso.refl (Opposite.op K)).prod j)
  have h : α.hom ≫ tensorDualHom K X = tensorDualHom K (DerivedCategory.Q.obj L) ≫ β.hom :=
    tensorHom_natural K j.hom
  have : IsIso (α.hom ≫ tensorDualHom K X) := h ▸ inferInstance
  exact IsIso.of_isIso_comp_left α.hom _

/-- The duality of an object `K` of `D(A)` ([Stacks, Tag 07VI]): the derived dual `Kᵛ` is perfect,
`K ⟶ (Kᵛ)ᵛ` is an isomorphism, and `L ⊗ᴸ Kᵛ ⟶ RHom(K, L)` is a natural isomorphism. -/
structure PerfectDerivedDuality
    (K : DerivedCategory (ModuleCat.{max u v} (ULift.{v} R))) : Prop where
  /-- The derived dual is perfect. -/
  dual_isPerfect : IsPerfect (derivedDual K)
  /-- The canonical biduality morphism `K ⟶ (Kᵛ)ᵛ` is an isomorphism. -/
  biduality_isIso : IsIso (biduality K)
  /-- Every component of the canonical comparison `L ⊗ᴸ Kᵛ ⟶ RHom(K, L)` is an isomorphism. -/
  tensorDualHom_isIso (L : DerivedCategory (ModuleCat.{max u v} (ULift.{v} R))) :
    IsIso (tensorDualHom K L)
  /-- The tensor--Hom comparison is natural in its target. -/
  tensorDualHom_naturality
      {L L' : DerivedCategory (ModuleCat.{max u v} (ULift.{v} R))} (f : L ⟶ L') :
    (derivedHomData (R := R)).tensor.map (f, 𝟙 (derivedDual K)) ≫ tensorDualHom K L' =
      tensorDualHom K L ≫ (derivedHomData (R := R)).hom.map (𝟙 (Opposite.op K), f)
  /-- Degree zero: there are isomorphisms `H⁰(L ⊗ᴸ Kᵛ) ≃+ Ext⁰(K, L)`, natural in `L`. -/
  exists_extZeroEquiv :
    ∃ e : ∀ L : DerivedCategory (ModuleCat.{max u v} (ULift.{v} R)),
        ((DerivedCategory.homologyFunctor (ModuleCat.{max u v} (ULift.{v} R)) 0).obj
            ((derivedHomData (R := R)).tensor.obj (L, derivedDual K)) :
          Type (max u v)) ≃+ (K ⟶ L),
      ∀ {L L' : DerivedCategory (ModuleCat.{max u v} (ULift.{v} R))} (f : L ⟶ L')
        (a : (DerivedCategory.homologyFunctor (ModuleCat.{max u v} (ULift.{v} R)) 0).obj
          ((derivedHomData (R := R)).tensor.obj (L, derivedDual K))),
        e L' ((DerivedCategory.homologyFunctor (ModuleCat.{max u v} (ULift.{v} R)) 0).map
            ((derivedHomData (R := R)).tensor.map (f, 𝟙 (derivedDual K))) a) = e L a ≫ f

/-- **Stacks 07VI.**  Let `K` be a perfect object of `D(A)`.  Then `Kᵛ = RHom(K, A)` is perfect, and
`K ⟶ (Kᵛ)ᵛ` and `L ⊗^L Kᵛ ⟶ RHom(K, L)` are isomorphisms.  In degree `0` the second one gives
`H⁰(L ⊗^L Kᵛ) = Ext⁰(K, L)`, naturally in `L`. -/
@[stacks 07VI, sga "6 I 7.7" "affine case", sga "6 I 7.3" "affine (ring) case"]
theorem isPerfect_derivedDual_and_naturalIsos
    (K : DerivedCategory (ModuleCat.{max u v} (ULift.{v} R))) (hK : IsPerfect K) :
    PerfectDerivedDuality K :=
  { dual_isPerfect := isPerfect_derivedDual K hK
    biduality_isIso := biduality_isIso K hK
    tensorDualHom_isIso := fun L ↦ tensorHom_isIso K L hK
    tensorDualHom_naturality := fun f ↦ tensorHom_natural K f
    exists_extZeroEquiv :=
      exists_extZeroEquiv_of K (fun L ↦ tensorHom_isIso K L hK)
        (fun f ↦ tensorHom_natural K f) }

end DCAG.Perfect
