/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.AlgebraicSpace.Points.DerivedFibreTensor
public import StacksFrontier.Algebra.Homology.DerivedCategory.BoundedBelowNaturalTransformations
public import StacksFrontier.Algebra.Homology.DerivedCategory.TruncGELTSingle
public import StacksFrontier.Algebra.Homology.PseudoCoherentLocalVanishing
public import StacksFrontier.Homology.DerivedCategory.IsZero
public import StacksFrontier.Homology.Tor.DerivedExtensionLocalizationComp
public import StacksFrontier.Homology.Tor.DerivedExtensionScalarsTotalComp

/-!
# A derived Nakayama lemma for complexes with finitely generated, unbounded cohomology

The algebraic content of GL26 **Lemma 2.9**
(`lem:support_is_cohomological_for_finite_type_cohomology`), Iyengar–Lipman–Neeman, Lemma A.1:

* `isZero_extendScalars_residueField_iff`: let `R` be a Noetherian ring, `𝔭` a prime and
  `M ∈ D(R)` with every cohomology module finitely generated (**no boundedness**).  The derived
  fibre `M ⊗ᴸ_R κ(𝔭)` (AxiomMath's `totalDerivedExtensionScalars`) vanishes iff every `Hⁱ(M)`
  vanishes at `𝔭`.
* `isZero_of_isZero_extendScalars_residueField`: the local case, `R` local Noetherian and
  `κ` its residue field: `M ⊗ᴸ_R κ = 0` implies `M = 0`.

AxiomMath has the derived Nakayama lemma only for pseudo-coherent (bounded above) complexes
(Stacks 068U, `StacksDraft.Perfect.isZero_homology_of_fibreCohomologyVanishes_maximalIdeal`);
there the highest cohomology module carries the argument, which is not available here.

## Proof

Over `R_𝔭` (flat, `Hⁱ(M ⊗ᴸ R_𝔭) = Hⁱ(M)_𝔭`; derived base change composes) the statement is local.
Over a local Noetherian `R` with maximal ideal `𝔪 = (a₁, …, aᵣ)` and `M ⊗ᴸ_R κ = 0`:

1. `M ⊗ᴸ_R κ[0] = 0` in `D(R)` (`isZero_homology_extendScalars_iff`, `DerivedFibreTensor.lean`:
   both are computed on a K-flat model of `M`).
2. The objects `P` with `M ⊗ᴸ_R P = 0` form a class closed under isomorphisms, shifts and
   extensions which contains `κ[0]`; by dévissage (`devissage_pow`, AxiomMath's
   `ObjectProperty.prop_of_isGE_of_isLE`) it contains
   every bounded complex whose cohomology modules are finitely generated and killed by a power of
   `𝔪`, in particular the Koszul object `N(a₁, …, aᵣ)` (AxiomMath's `iteratedSmulCone`, bounded in
   `[-r, 0]` with cohomology killed by powers of the `aᵢ`).
3. `M ⊗ᴸ N(a₁, …, aᵣ) = 0` gives `M = 0` (`isZero_of_isZero_tensor_iteratedSmulCone`): in the
   triangle `C --aᵢ--> C ⟶ C' ⟶` with `C' = 0`, multiplication by `aᵢ ∈ 𝔪` is surjective on each
   finitely generated `Hʲ(C)` (finite generation propagates through cones over a Noetherian ring),
   so `Hʲ(C) = 0` by Nakayama; descend the list.

## References

* [GL26, Lemma 2.9]
* [ILN15, Lemma A.1]
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated ZeroObject

universe u

attribute [local instance] HasDerivedCategory.standard DerivedCategory.homologyFunctor_linear

namespace FourierMukai.AlgebraicSpace.DerivedNakayama

variable {R : Type u} [CommRing R]

open CochainComplex.DerivedTensor (canonicalDerivedTensorProductFunctor)
open DerivedCategory (isZero_iff_forall_isZero_homology)

/-- Every cohomology module is finitely generated. -/
def FGHomology (X : DerivedCategory (ModuleCat.{u} R)) : Prop :=
  ∀ i : ℤ, Module.Finite R ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).obj X)

/-- If every cohomology module of `X ∈ D(R)` is finitely generated and `Y ≅ X`, then every
cohomology module of `Y` is finitely generated. -/
theorem FGHomology.of_iso {X Y : DerivedCategory (ModuleCat.{u} R)} (e : X ≅ Y)
    (h : FGHomology X) (i : ℤ) :
    Module.Finite R ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).obj Y) :=
  have := h i
  Module.Finite.equiv ((DerivedCategory.homologyFunctor _ i).mapIso e).toLinearEquiv

/-- Over a Noetherian ring, finitely generated cohomology is stable under cones. -/
theorem fgHomology_obj₃ [IsNoetherianRing R] (T : Triangle (DerivedCategory (ModuleCat.{u} R)))
    (hT : T ∈ distTriang _) (h₁ : FGHomology T.obj₁) (h₂ : FGHomology T.obj₂) :
    FGHomology T.obj₃ := by
  intro i
  have hex := (DerivedCategory.HomologySequence.exact₃ T hT i (i + 1))
  rw [ShortComplex.moduleCat_exact_iff_range_eq_ker] at hex
  have := h₂ i
  have := h₁ (i + 1)
  let g := (DerivedCategory.HomologySequence.δ T i (i + 1)).hom
  let f := ((DerivedCategory.homologyFunctor _ i).map T.mor₂).hom
  rw [Module.finite_def]
  refine Submodule.fg_of_fg_map_of_fg_inf_ker g ?_ ?_
  · exact IsNoetherian.noetherian _
  · rw [top_inf_eq]
    rw [← hex, LinearMap.range_eq_map]
    exact Module.Finite.fg_top.map f

/-! ### Nakayama and the Koszul descent over a local Noetherian ring -/

section Local

open IsLocalRing StacksDraft.PseudoCoherence

/-- **Nakayama**: over a local ring, a finitely generated module on which an element of the
maximal ideal acts surjectively is zero. -/
theorem subsingleton_of_forall_eq_smul [IsLocalRing R] {N : Type u} [AddCommGroup N]
    [Module R N] [Module.Finite R N] {a : R} (ha : a ∈ maximalIdeal R)
    (h : ∀ y : N, ∃ x, y = a • x) : Subsingleton N := by
  have hle : (⊤ : Submodule R N) ≤ (Ideal.span {a}) • ⊤ := by
    intro y _
    obtain ⟨x, rfl⟩ := h y
    exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self a) trivial
  have hjac : Ideal.span {a} ≤ (⊥ : Ideal R).jacobson := by
    rw [jacobson_eq_maximalIdeal ⊥ bot_ne_top]
    exact (Ideal.span_singleton_le_iff_mem _).2 ha
  have h0 := Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (Ideal.span {a}) ⊤
    Module.Finite.fg_top hle hjac
  exact (Submodule.subsingleton_iff R).1 (subsingleton_of_bot_eq_top h0.symm)

/-- `M ⊗ᴸ N(l)` has finitely generated cohomology when `M` has, over a Noetherian ring. -/
theorem fgHomology_tensor_iteratedSmulCone [IsNoetherianRing R]
    {M : DerivedCategory (ModuleCat.{u} R)} (hM : FGHomology M) :
    ∀ l : List R, FGHomology
      (((canonicalDerivedTensorProductFunctor R).obj M).obj (iteratedSmulCone l))
  | [] => FGHomology.of_iso (CochainComplex.DerivedTensor.derivedTensorProductRightUnitorIso M).symm
      hM
  | a :: l => by
    obtain ⟨g, k, hT⟩ := exists_distTriang_tensor_iteratedSmulCone_cons M a l
    exact fgHomology_obj₃ _ hT (fgHomology_tensor_iteratedSmulCone hM l)
      (fgHomology_tensor_iteratedSmulCone hM l)

/-- **The Koszul descent** over a local Noetherian ring: if `M` has finitely generated
cohomology, `l` is a list of elements of the maximal ideal and `M ⊗ᴸ N(l) = 0`, then `M = 0`.
(AxiomMath's `exists_smul_eq_zero_of_isZero_tensor_iteratedSmulCone` is the pseudo-coherent
version; here Nakayama is applied to each finitely generated cohomology module.) -/
theorem isZero_of_isZero_tensor_iteratedSmulCone [IsLocalRing R] [IsNoetherianRing R]
    {M : DerivedCategory (ModuleCat.{u} R)} (hM : FGHomology M) :
    ∀ l : List R, (∀ a ∈ l, a ∈ maximalIdeal R) →
      IsZero (((canonicalDerivedTensorProductFunctor R).obj M).obj (iteratedSmulCone l)) → IsZero M
  | [], _, h => h.of_iso (CochainComplex.DerivedTensor.derivedTensorProductRightUnitorIso M).symm
  | a :: l, hl, h => by
    obtain ⟨g, k, hT⟩ := exists_distTriang_tensor_iteratedSmulCone_cons M a l
    refine isZero_of_isZero_tensor_iteratedSmulCone hM l
      (fun b hb ↦ hl b (List.mem_cons_of_mem a hb)) ?_
    have hiso : IsIso
        (a • 𝟙 (((canonicalDerivedTensorProductFunctor R).obj M).obj (iteratedSmulCone l))) :=
      (Triangle.isZero₃_iff_isIso₁ _ hT).1 h
    rw [isZero_iff_forall_isZero_homology]
    intro i
    have := fgHomology_tensor_iteratedSmulCone hM l i
    let φ := (DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).map
      (a • 𝟙 (((canonicalDerivedTensorProductFunctor R).obj M).obj (iteratedSmulCone l)))
    have hsurj := (ModuleCat.epi_iff_surjective φ).1 inferInstance
    have hφ : ∀ x, φ.hom x = a • x := fun x ↦ by
      change ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).map
        (a • 𝟙 (((canonicalDerivedTensorProductFunctor R).obj M).obj (iteratedSmulCone l)))).hom x =
          a • x
      rw [Functor.map_smul, CategoryTheory.Functor.map_id, ModuleCat.hom_smul,
        LinearMap.smul_apply, ModuleCat.id_apply]
    have := subsingleton_of_forall_eq_smul (N :=
      (DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).obj
        (((canonicalDerivedTensorProductFunctor R).obj M).obj (iteratedSmulCone l)))
      (hl a List.mem_cons_self) (fun y ↦ by
        obtain ⟨x, hx⟩ := hsurj y
        exact ⟨x, by rw [← hx, hφ]⟩)
    exact ModuleCat.isZero_of_subsingleton _

end Local

/-! ### Dévissage of modules killed by a power of a maximal ideal -/

section ModuleDevissage

variable (I : Ideal R) [I.IsMaximal] (S : ModuleCat.{u} R → Prop)
  (hiso : ∀ {X Y : ModuleCat.{u} R}, (X ≅ Y) → S X → S Y)
  (hzero : ∀ X : ModuleCat.{u} R, IsZero X → S X)
  (hext : ∀ X : ShortComplex (ModuleCat.{u} R), X.ShortExact → S X.X₁ → S X.X₃ → S X.X₂)
  (hκ : S (ModuleCat.of R (R ⧸ I)))

omit [I.IsMaximal] in
include hiso hzero hext hκ in
/-- Finite products of `R ⧸ I` satisfy `S`. -/
theorem devissage_pi : ∀ n : ℕ, S (ModuleCat.of R (Fin n → R ⧸ I))
  | 0 => hzero _ (ModuleCat.isZero_of_subsingleton _)
  | n + 1 => by
    let e : ((R ⧸ I) × (Fin n → R ⧸ I)) ≃ₗ[R] (Fin (n + 1) → R ⧸ I) :=
      Fin.consLinearEquiv R (fun _ ↦ R ⧸ I)
    refine hiso e.toModuleIso ?_
    let X := ModuleCat.shortComplexOfCompEqZero (LinearMap.inl R (R ⧸ I) (Fin n → R ⧸ I))
      (LinearMap.snd R (R ⧸ I) (Fin n → R ⧸ I)) (by ext; simp)
    exact hext X (ModuleCat.shortComplex_shortExact X Function.Exact.inl_snd
      LinearMap.inl_injective LinearMap.snd_surjective) hκ (devissage_pi n)

include hiso hzero hext hκ in
/-- Finitely generated modules killed by `I` satisfy `S`: they are finite-dimensional
vector spaces over `R ⧸ I`. -/
theorem devissage_torsionBy (T : Type u) [AddCommGroup T] [Module R T] [Module.Finite R T]
    (hT : Module.IsTorsionBySet R T I) : S (ModuleCat.of R T) := by
  let := hT.module
  let : Field (R ⧸ I) := Ideal.Quotient.field I
  have : Module.Finite (R ⧸ I) T := Module.Finite.of_restrictScalars_finite R (R ⧸ I) T
  let b := Module.finBasis (R ⧸ I) T
  refine hiso (b.equivFun.restrictScalars R).toModuleIso.symm ?_
  exact devissage_pi I S hiso hzero hext hκ _

include hiso hzero hext hκ in
/-- **Dévissage**: over a Noetherian ring, finitely generated modules killed by a power of a
maximal ideal `I` satisfy every property `S` closed under isomorphisms and extensions, holding
for zero modules and for `R ⧸ I`. -/
theorem devissage_pow [IsNoetherianRing R] :
    ∀ (c : ℕ) (T : Type u) [AddCommGroup T] [Module R T] [Module.Finite R T],
      (∀ r ∈ I ^ c, ∀ x : T, r • x = 0) → S (ModuleCat.of R T)
  | 0, T, _, _, _, h => by
    have : Subsingleton T := ⟨fun x y ↦ by
      rw [← one_smul R x, ← one_smul R y, h 1 (by simp) x, h 1 (by simp) y]⟩
    exact hzero _ (ModuleCat.isZero_of_subsingleton _)
  | c + 1, T, _, _, _, h => by
    let N : Submodule R T := I • ⊤
    let X := ModuleCat.shortComplexOfCompEqZero N.subtype N.mkQ (by ext; simp)
    refine hext X (ModuleCat.shortComplex_shortExact X (LinearMap.exact_subtype_mkQ N)
      N.injective_subtype N.mkQ_surjective) ?_ ?_
    · refine devissage_pow c N (fun r hr x ↦ ?_)
      apply Subtype.ext
      rw [Submodule.coe_smul, Submodule.coe_zero]
      have hx : (x : T) ∈ N := x.2
      refine Submodule.smul_induction_on hx (fun a ha y _ ↦ ?_) (fun y z hy hz ↦ ?_)
      · rw [smul_smul]
        exact h _ (by rw [pow_succ]; exact Ideal.mul_mem_mul hr ha) y
      · rw [smul_add, hy, hz, add_zero]
    · refine devissage_torsionBy I S hiso hzero hext hκ (T ⧸ N) (fun x a ↦ ?_)
      obtain ⟨y, rfl⟩ := N.mkQ_surjective x
      rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact Submodule.smul_mem_smul a.2 trivial

end ModuleDevissage

/-! ### The Koszul object -/

section KoszulObject

open StacksDraft.PseudoCoherence

/-- `R[0]` has finitely generated cohomology. -/
theorem fgHomology_single_self : FGHomology ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj
    (ModuleCat.of R R)) := by
  intro i
  by_cases hi : i = 0
  · subst hi
    let e : (DerivedCategory.homologyFunctor (ModuleCat.{u} R) 0).obj
      ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj (ModuleCat.of R R)) ≅
        ModuleCat.of R R :=
      (DerivedCategory.singleFunctorCompHomologyFunctorIso (ModuleCat.{u} R) 0).app
        (ModuleCat.of R R)
    exact Module.Finite.equiv e.toLinearEquiv.symm
  · have : Subsingleton ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).obj
      ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj
        (ModuleCat.of R R))) := by
      apply ModuleCat.subsingleton_of_isZero
      rcases lt_or_gt_of_ne hi with h | h
      · exact DerivedCategory.isZero_of_isGE _ 0 i h
      · exact DerivedCategory.isZero_of_isLE _ 0 i h
    infer_instance

/-- Koszul objects have finitely generated cohomology over a Noetherian ring. -/
theorem fgHomology_iteratedSmulCone [IsNoetherianRing R] :
    ∀ l : List R, FGHomology (iteratedSmulCone l)
  | [] => fgHomology_single_self
  | a :: l => by
    obtain ⟨g, k, hT⟩ := exists_distTriang_iteratedSmulCone_cons a l
    exact fgHomology_obj₃ _ hT (fgHomology_iteratedSmulCone l) (fgHomology_iteratedSmulCone l)

/-- Koszul objects are bounded: `N(l) ∈ D^{[-|l|, 0]}`. -/
theorem iteratedSmulCone_bounds :
    ∀ l : List R, (iteratedSmulCone l).IsLE 0 ∧ (iteratedSmulCone l).IsGE (-(l.length : ℤ))
  | [] => ⟨inferInstanceAs (((DerivedCategory.singleFunctor _ 0).obj _).IsLE 0),
      by simpa using inferInstanceAs (((DerivedCategory.singleFunctor _ 0).obj _).IsGE 0)⟩
  | a :: l => by
    obtain ⟨g, k, hT⟩ := exists_distTriang_iteratedSmulCone_cons a l
    obtain ⟨hle, hge⟩ := iteratedSmulCone_bounds l
    refine ⟨(DerivedCategory.isLE_iff _ 0).2 fun i hi ↦ ?_,
      (DerivedCategory.isGE_iff _ _).2 fun i hi ↦ ?_⟩
    · exact (DerivedCategory.HomologySequence.exact₃ _ hT i (i + 1)).isZero_X₂
        ((DerivedCategory.isZero_of_isLE (iteratedSmulCone l) 0 i hi (hX := hle)).eq_of_src _ _)
        ((DerivedCategory.isZero_of_isLE (iteratedSmulCone l) 0 (i + 1) (by lia)
          (hX := hle)).eq_of_tgt _ _)
    · simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at hi
      exact (DerivedCategory.HomologySequence.exact₃ _ hT i (i + 1)).isZero_X₂
        ((DerivedCategory.isZero_of_isGE (iteratedSmulCone l) _ i (by lia)
          (hX := hge)).eq_of_src _ _)
        ((DerivedCategory.isZero_of_isGE (iteratedSmulCone l) _ (i + 1) (by lia)
          (hX := hge)).eq_of_tgt _ _)

/-- If the members of `l` generate `I` (finitely generated), every cohomology module of `N(l)` is
killed by a power of `I`. -/
theorem exists_pow_smul_homology_iteratedSmulCone (l : List R) (I : Ideal R)
    (hl : Ideal.span {x | x ∈ l} = I) (i : ℤ) :
    ∃ c : ℕ, ∀ r ∈ I ^ c, ∀ z : (DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).obj
      (iteratedSmulCone l),
      r • z = 0 := by
  classical
  have hrad : I ≤ (Module.annihilator R
    ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).obj (iteratedSmulCone l))).radical := by
    rw [← hl, Ideal.span_le]
    intro b hb
    obtain ⟨N, hN⟩ := exists_pow_smul_homology_iteratedSmulCone_eq_zero l b hb
    exact ⟨N, Module.mem_annihilator.2 fun z ↦ hN i z⟩
  have hfg : I.FG := ⟨l.toFinset, by rw [← hl]; simp⟩
  obtain ⟨c, hc⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hrad hfg
  exact ⟨c, fun r hr z ↦ Module.mem_annihilator.1 (hc hr) z⟩

end KoszulObject

/-! ### The derived Nakayama lemma over a local Noetherian ring -/

section LocalNakayama

open IsLocalRing StacksDraft.PseudoCoherence

variable [IsLocalRing R] [IsNoetherianRing R]

omit [IsNoetherianRing R] in
/-- If the derived fibre `M ⊗ᴸ_R κ` at the closed point vanishes, so does the derived tensor product
of `M` with the complex `(R / 𝔪)[0]`. -/
private lemma isZero_tensorLeft_obj_residueField {M : DerivedCategory (ModuleCat.{u} R)}
    (h : IsZero ((CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u}
      (algebraMap R (ResidueField R))).functor.obj M)) :
    IsZero (((canonicalDerivedTensorProductFunctor R).obj M).obj
      ((DerivedCategory.singleFunctor _ 0).obj (ModuleCat.of R (R ⧸ maximalIdeal R)))) := by
  change IsZero (((CochainComplex.DerivedTensor.canonicalDerivedTensorProduct R).tensor.obj M).obj
    ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj (ModuleCat.of R (ResidueField R))))
  rw [isZero_iff_forall_isZero_homology]
  intro i
  exact (isZero_homology_extendScalars_iff (ResidueField R) M i).1
    ((DerivedCategory.homologyFunctor _ i).map_isZero h)

/-- Let `Pr` be a property of objects of `D(R)` closed under isomorphisms, shifts and extensions
which holds for the zero objects and for `(R / 𝔪)[0]`.  If the members of `l` generate `𝔪`, then
`Pr` holds for the Koszul object of `l`. -/
private lemma iteratedSmulCone_of_residueField
    (Pr : ObjectProperty (DerivedCategory (ModuleCat.{u} R)))
    (hiso : ∀ {X Y : DerivedCategory (ModuleCat.{u} R)}, (X ≅ Y) → Pr X → Pr Y)
    (hshift : ∀ (X : DerivedCategory (ModuleCat.{u} R)) (n : ℤ), Pr X → Pr (X⟦n⟧))
    (hext : ∀ T ∈ distTriang (DerivedCategory (ModuleCat.{u} R)),
      Pr T.obj₁ → Pr T.obj₃ → Pr T.obj₂)
    (hzero : ∀ X : DerivedCategory (ModuleCat.{u} R), IsZero X → Pr X)
    (hκ : Pr ((DerivedCategory.singleFunctor _ 0).obj (ModuleCat.of R (R ⧸ maximalIdeal R))))
    (l : List R) (hl : Ideal.span {x | x ∈ l} = maximalIdeal R) : Pr (iteratedSmulCone l) := by
  -- modules killed by a power of the maximal ideal lie in `Pr`
  let S : ModuleCat.{u} R → Prop := fun Y ↦ Pr ((DerivedCategory.singleFunctor _ 0).obj Y)
  have hS : ∀ (c : ℕ) (T : Type u) [AddCommGroup T] [Module R T] [Module.Finite R T],
      (∀ r ∈ maximalIdeal R ^ c, ∀ x : T, r • x = 0) → S (ModuleCat.of R T) :=
    devissage_pow (maximalIdeal R) S
      (fun e hX ↦ hiso ((DerivedCategory.singleFunctor _ 0).mapIso e) hX)
      (fun X hX ↦ hzero _ ((DerivedCategory.singleFunctor _ 0).map_isZero hX))
      (fun X hX h₁ h₃ ↦ hext _ hX.singleTriangle_distinguished h₁ h₃) hκ
  have : Pr.IsClosedUnderIsomorphisms := ⟨hiso⟩
  have : Pr.IsStableUnderShift ℤ := ⟨fun n ↦ ⟨fun X ↦ hshift X n⟩⟩
  have : Pr.IsTriangulatedClosed₂ := .mk' hext
  -- bounded complexes with such cohomology lie in `Pr`
  obtain ⟨hle, hge⟩ := iteratedSmulCone_bounds l
  refine Pr.prop_of_isGE_of_isLE (-(l.length : ℤ)) l.length _ hge (by simpa using hle)
    fun i _ _ ↦ ?_
  have := fgHomology_iteratedSmulCone l i
  obtain ⟨c, hc⟩ := exists_pow_smul_homology_iteratedSmulCone l (maximalIdeal R) hl i
  exact hS c _ hc

/-- **Derived Nakayama over a local Noetherian ring, for unbounded complexes**: if every
cohomology module of `M ∈ D(R)` is finitely generated and the derived fibre
`M ⊗ᴸ_R κ` at the closed point vanishes, then `M = 0`. -/
theorem isZero_of_isZero_extendScalars_residueField {M : DerivedCategory (ModuleCat.{u} R)}
    (hM : FGHomology M)
    (h : IsZero ((CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u}
      (algebraMap R (ResidueField R))).functor.obj M)) : IsZero M := by
  let F := (canonicalDerivedTensorProductFunctor R).obj M
  let Pr : ObjectProperty (DerivedCategory (ModuleCat.{u} R)) := fun P ↦ IsZero (F.obj P)
  have hiso : ∀ {X Y : DerivedCategory (ModuleCat.{u} R)}, (X ≅ Y) → Pr X → Pr Y :=
    fun e hX ↦ hX.of_iso (F.mapIso e).symm
  have hshift : ∀ (X : DerivedCategory (ModuleCat.{u} R)) (n : ℤ), Pr X → Pr (X⟦n⟧) :=
    fun X n hX ↦ ((shiftFunctor _ n).map_isZero hX).of_iso ((F.commShiftIso n).app X)
  have hext : ∀ T ∈ distTriang (DerivedCategory (ModuleCat.{u} R)), Pr T.obj₁ → Pr T.obj₃ →
      Pr T.obj₂ := fun T hT h₁ h₃ ↦
    Triangle.isZero₂_of_isZero₁₃ _ (F.map_distinguished T hT) h₁ h₃
  -- the Koszul object on generators of the maximal ideal
  obtain ⟨s, hs⟩ := (IsNoetherian.noetherian (maximalIdeal R) : (maximalIdeal R).FG)
  let l := s.toList
  have hl : Ideal.span {x | x ∈ l} = maximalIdeal R := by
    rw [← hs]; congr 1; ext x; simp [l]
  have hlm : ∀ a ∈ l, a ∈ maximalIdeal R := fun a ha ↦ by
    rw [← hl]; exact Ideal.subset_span ha
  have hN : Pr (iteratedSmulCone l) := iteratedSmulCone_of_residueField Pr hiso hshift hext
    (fun _ hX ↦ F.map_isZero hX) (isZero_tensorLeft_obj_residueField h) l hl
  exact isZero_of_isZero_tensor_iteratedSmulCone hM l hlm hN

end LocalNakayama

/-! ### At a prime of a Noetherian ring -/

section AtPrime

open IsLocalRing CochainComplex.DerivedExtensionScalars

variable [IsNoetherianRing R] (p : Ideal R) [p.IsPrime]

omit [IsNoetherianRing R] in
/-- The localization `M ↦ M_𝔭 = M ⊗ᴸ_R R_𝔭`, as a functor from `D(R)` to `D(R_𝔭)`.  An
abbreviation, so that the shift and the exactness of the derived extension of scalars apply. -/
abbrev derivedLocalization :
    DerivedCategory (ModuleCat.{u} R) ⥤ DerivedCategory (ModuleCat.{u} (Localization.AtPrime p)) :=
  (totalDerivedExtensionScalars.{u, u, u} (algebraMap R (Localization.AtPrime p))).functor

omit [IsNoetherianRing R] in
/-- Over the localization: `Hⁱ(M ⊗ᴸ_R R_𝔭) ≅ R_𝔭 ⊗_R Hⁱ(M)`. -/
def homologyLocalizationIso (M : DerivedCategory (ModuleCat.{u} R)) (i : ℤ) :
    (DerivedCategory.homologyFunctor (ModuleCat.{u} (Localization.AtPrime p)) i).obj
        ((totalDerivedExtensionScalars.{u, u, u}
          (algebraMap R (Localization.AtPrime p))).functor.obj M) ≅
      ModuleCat.of (Localization.AtPrime p)
        (TensorProduct R (Localization.AtPrime p)
          ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).obj M)) :=
  have hf : (algebraMap R (Localization.AtPrime p)).Flat := by
    rw [RingHom.flat_algebraMap_iff]; infer_instance
  (RingTheory.TorIndependence.flatDerivedHomologyIso
      (algebraMap R (Localization.AtPrime p)) hf i).app M ≪≫
    StacksDraft.PseudoCoherence.extendScalarsTensorIso _

omit [IsNoetherianRing R] in
/-- A module is zero after localizing at `𝔭` iff every element is killed by an element
outside `𝔭`. -/
theorem subsingleton_localization_iff (N : Type u) [AddCommGroup N] [Module R N] :
    Subsingleton (TensorProduct R (Localization.AtPrime p) N) ↔
      ∀ y : N, ∃ s : R, s ∉ p ∧ s • y = 0 := by
  have hloc : IsLocalizedModule p.primeCompl
      (TensorProduct.mk R (Localization.AtPrime p) N 1) :=
    (isLocalizedModule_iff_isBaseChange p.primeCompl (Localization.AtPrime p) _).2
      (TensorProduct.isBaseChange R _ (Localization.AtPrime p))
  constructor
  · intro h y
    obtain ⟨⟨s, hs⟩, hsy⟩ := (IsLocalizedModule.eq_zero_iff p.primeCompl
      (TensorProduct.mk R (Localization.AtPrime p) N 1) (m := y)).1 (Subsingleton.elim _ _)
    exact ⟨s, hs, hsy⟩
  · intro h
    refine ⟨fun z w ↦ ?_⟩
    suffices hz : ∀ z : TensorProduct R (Localization.AtPrime p) N, z = 0 by rw [hz z, hz w]
    intro z
    obtain ⟨⟨y, s⟩, hz⟩ := IsLocalizedModule.surj p.primeCompl
      (TensorProduct.mk R (Localization.AtPrime p) N 1) z
    obtain ⟨t, ht, hty⟩ := h y
    have hy : (TensorProduct.mk R (Localization.AtPrime p) N 1) y = 0 :=
      (IsLocalizedModule.eq_zero_iff p.primeCompl _).2 ⟨⟨t, ht⟩, hty⟩
    rw [hy] at hz
    have hu := IsLocalizedModule.map_units (TensorProduct.mk R (Localization.AtPrime p) N 1) s
    rw [Module.End.isUnit_iff] at hu
    exact hu.1 (by rw [map_zero]; exact hz)

/-- **Derived Nakayama at a prime of a Noetherian ring, for unbounded complexes** (the algebraic
content of GL26 **Lemma 2.9**, `lem:support_is_cohomological_for_finite_type_cohomology`, after
Iyengar–Lipman–Neeman, Lemma A.1): let `R` be Noetherian, `𝔭` a prime and `M ∈ D(R)` with finitely
generated cohomology modules (no boundedness).  Then the derived fibre `M ⊗ᴸ_R κ(𝔭)` vanishes iff
every `Hⁱ(M)` vanishes at `𝔭` (every element is killed by an element outside `𝔭`). -/
theorem isZero_extendScalars_residueField_iff {M : DerivedCategory (ModuleCat.{u} R)}
    (hM : FGHomology M) :
    IsZero ((totalDerivedExtensionScalars.{u, u, u} (algebraMap R p.ResidueField)).functor.obj M) ↔
      ∀ (i : ℤ) (y : (DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).obj M),
        ∃ s : R, s ∉ p ∧ s • y = 0 := by
  let Rp := Localization.AtPrime p
  let f := algebraMap R Rp
  let g := algebraMap Rp (ResidueField Rp)
  have hgf : g.comp f = algebraMap R p.ResidueField :=
    (IsScalarTower.algebraMap_eq R Rp p.ResidueField).symm
  let Mp := (totalDerivedExtensionScalars.{u, u, u} f).functor.obj M
  have e : (totalDerivedExtensionScalars.{u, u, u} g).functor.obj Mp ≅
      (totalDerivedExtensionScalars.{u, u, u} (g.comp f)).functor.obj M :=
    (totalDerivedExtensionScalarsComp.{u, u} f g).app M
  rw [← hgf, ← e.isZero_iff]
  have hMp : FGHomology Mp := fun i ↦
    have := hM i
    Module.Finite.equiv (homologyLocalizationIso p M i).toLinearEquiv.symm
  have hzMp : IsZero Mp ↔ ∀ (i : ℤ)
      (y : (DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).obj M), ∃ s : R,
        s ∉ p ∧ s • y = 0 := by
    rw [isZero_iff_forall_isZero_homology]
    refine forall_congr' fun i ↦ ?_
    rw [(homologyLocalizationIso p M i).isZero_iff, ← subsingleton_localization_iff p]
    exact ⟨fun h ↦ ModuleCat.subsingleton_of_isZero h,
      fun h ↦ ModuleCat.isZero_of_subsingleton _⟩
  rw [← hzMp]
  exact ⟨isZero_of_isZero_extendScalars_residueField hMp,
    fun h ↦ (totalDerivedExtensionScalars.{u, u, u} g).functor.map_isZero h⟩

end AtPrime

end FourierMukai.AlgebraicSpace.DerivedNakayama
