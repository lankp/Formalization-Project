/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Variety/NumericalIntersections/Positivity.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.PropertiesOfSchemes.SectionExtension.AmpleConsumers
public import SchemeTheory.Varieties.NumericalIntersections.Additivity
public import SchemeTheory.Varieties.NumericalIntersections.PositivityComponents
public import SchemeTheory.Varieties.NumericalIntersections.PositivityDivisor
public import SchemeTheory.Varieties.NumericalIntersections.PositivityZeroDim

/-!
# Positivity of the intersection number of ample invertible modules

[Stacks, Tag 0BEV]: let `k` be a field, let `X` be a scheme proper over `k`, let `i : Z ⟶ X` be a
closed subscheme of dimension `d` and let `𝓛_1, …, 𝓛_d` be ample invertible `𝒪_X`-modules. Then

`(𝓛_1 ⋯ 𝓛_d · Z) > 0`.

## Main results

* `AlgebraicGeometry.topologicalKrullDim_subscheme_of_isEffectiveCartierDivisor`: a nonempty
  effective Cartier divisor on an integral scheme of finite type over a field has dimension one
  less.
* `AlgebraicGeometry.intersectionNumber_update_tensorPower`: replacing one entry of the family by
  its `n`-th tensor power multiplies the intersection number by `n`.
* `AlgebraicGeometry.intersectionNumber_pos`: the intersection number of ample invertible modules
  with a closed subscheme is positive ([Stacks, Tag 0BEV]).

## References

* [Stacks Project, Tag 0BEV](https://stacks.math.columbia.edu/tag/0BEV)
* [Stacks Project, Tag 0BES](https://stacks.math.columbia.edu/tag/0BES)
* [Stacks Project, Tag 0BEU](https://stacks.math.columbia.edu/tag/0BEU)
* [Stacks Project, Tag 0BER](https://stacks.math.columbia.edu/tag/0BER)
* [Stacks Project, Tag 0BEW](https://stacks.math.columbia.edu/tag/0BEW)
* [Stacks Project, Tag 0A21](https://stacks.math.columbia.edu/tag/0A21)
* [Stacks Project, Tag 0BCN](https://stacks.math.columbia.edu/tag/0BCN)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite
open DCAG.SheafOfModules.TensorPower (tensorPower tensorPowerOneIso tensorPowerSuccIso)

universe u

namespace AlgebraicGeometry

/-! ### The dimension of an effective Cartier divisor -/

/-- A nonempty effective Cartier divisor on an integral scheme of finite type over a field has
dimension one less than the scheme. -/
theorem topologicalKrullDim_subscheme_of_isEffectiveCartierDivisor (k : Type u) [Field k]
    {Y : Scheme.{u}} (g : Y ⟶ Spec (.of k)) [LocallyOfFiniteType g] [IsIntegral Y]
    (D : Y.IdealSheafData) (hD : DCAG.Divisors.IsEffectiveCartierDivisor D)
    [Nonempty D.subscheme] {d : ℕ} (hdim : topologicalKrullDim Y = ((d + 1 : ℕ) : WithBot ℕ∞)) :
    topologicalKrullDim D.subscheme = (d : WithBot ℕ∞) := by
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian g
  rw [topologicalKrullDim_eq_iSup_trdeg_residueField k D.subscheme (D.subschemeι ≫ g)]
  have hvalue (ξ : genericPoints D.subscheme) :
      letI : Algebra k (D.subscheme.residueField ξ.1) :=
        ((Scheme.ΓSpecIso (.of k)).inv ≫ (D.subschemeι ≫ g).appTop ≫
          D.subscheme.Γevaluation ξ.1).hom.toAlgebra
      (Cardinal.toENat (Algebra.trdeg k (D.subscheme.residueField ξ.1)) : WithBot ℕ∞) =
        (d : WithBot ℕ∞) := by
    let : Algebra k (Y.residueField (D.subschemeι ξ.1)) :=
      ((Scheme.ΓSpecIso (.of k)).inv ≫ g.appTop ≫
        Y.Γevaluation (D.subschemeι ξ.1)).hom.toAlgebra
    let : Algebra k (D.subscheme.residueField ξ.1) :=
      ((Scheme.ΓSpecIso (.of k)).inv ≫ (D.subschemeι ≫ g).appTop ≫
        D.subscheme.Γevaluation ξ.1).hom.toAlgebra
    rw [← trdeg_residueField_of_surjectiveOnStalks k g D.subschemeι ξ.1]
    have hlocal := ringKrullDim_stalk_eq_one_of_isEffectiveCartierDivisor D hD ξ.1
      ⟨⟨closure {ξ.1}, ξ.2⟩, rfl⟩
    have hformula := topologicalKrullDimAt_eq_trdeg_add_krullDim_stalk k Y g
      (D.subschemeι ξ.1)
    rw [← topologicalKrullDim_eq_topologicalKrullDimAt_of_irreducible k Y g
      (D.subschemeι ξ.1), hdim, hlocal] at hformula
    refine ENat.WithBot.add_one_cancel.mp ?_
    simpa only [Nat.cast_add, Nat.cast_one] using hformula.symm
  simp_rw [hvalue]
  have : Nonempty (genericPoints D.subscheme) := by
    obtain ⟨x⟩ := ‹Nonempty D.subscheme›
    exact ⟨genericPoints.ofComponent
      ⟨irreducibleComponent x, irreducibleComponent_mem_irreducibleComponents x⟩⟩
  simp

/-! ### Replacing one module by a tensor power -/

/-- Let `𝓛` and `𝓜` be families of invertible modules with `𝓛_j ≅ 𝓜_j` that agree away from `j`.
Then the intersection number of `𝓛` is the sum of that of `𝓜` and that of the family `𝓜` with `𝓜_j`
replaced by its zeroth tensor power. -/
private theorem intersectionNumber_eq_update_zeroPower_add (k : Type u) [Field k]
    {X Z : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProper f] (i : Z ⟶ X) [IsClosedImmersion i]
    (d : ℕ) (hd : topologicalKrullDim Z ≤ (d : WithBot ℕ∞)) (L M : Fin d → X.Modules)
    [∀ q, DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (L q)]
    [∀ q, DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (M q)]
    (j : Fin d) (hoff : ∀ q, q ≠ j → M q = L q) (e : L j ≅ M j) :
    haveI : ∀ q, DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2
        (Function.update M j (tensorPower X.presheaf X.ringCatSheaf.2 (M j) 0) q) :=
      isInvertible_update M j _
    intersectionNumber k f i d hd L = intersectionNumber k f i d hd M +
      intersectionNumber k f i d hd
        (Function.update M j (tensorPower X.presheaf X.ringCatSheaf.2 (M j) 0)) := by
  have : ∀ q, DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2
      (Function.update M j (tensorPower X.presheaf X.ringCatSheaf.2 (M j) 0) q) :=
    isInvertible_update M j _
  exact intersectionNumber_tensor k f i d hd j L M
    (Function.update M j (tensorPower X.presheaf X.ringCatSheaf.2 (M j) 0)) hoff
    (fun q hq ↦ (Function.update_of_ne hq _ _).trans (hoff q hq))
    (e ≪≫ (DCAG.SheafOfModules.Invertible.tensorProductRightUnitor X.presheaf
        X.ringCatSheaf.2 (M j)).symm ≪≫ eqToIso (congrArg
          (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
            ⟨X.presheaf, Presheaf.isSheaf_of_isSheaf_comp _ X.presheaf
              (forget₂ CommRingCat RingCat) X.ringCatSheaf.2⟩).obj (M j)).obj)
          ((DCAG.SheafOfModules.TensorPower.tensorPower_zero X.presheaf
              X.ringCatSheaf.2 (M j)).symm.trans (Function.update_self j _ M).symm)))

/-- Replacing one entry of the family by its zeroth tensor power makes the intersection number
zero. -/
theorem intersectionNumber_update_tensorPower_zero (k : Type u) [Field k] {X Z : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [IsProper f] (i : Z ⟶ X) [IsClosedImmersion i] (d : ℕ)
    (hd : topologicalKrullDim Z ≤ (d : WithBot ℕ∞)) (L : Fin d → X.Modules)
    [∀ q, DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (L q)] (j : Fin d) :
    haveI : ∀ q, DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2
        (Function.update L j (tensorPower X.presheaf X.ringCatSheaf.2 (L j) 0) q) :=
      isInvertible_update L j _
    intersectionNumber k f i d hd
      (Function.update L j (tensorPower X.presheaf X.ringCatSheaf.2 (L j) 0)) = 0 := by
  have : ∀ q, DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2
      (Function.update L j (tensorPower X.presheaf X.ringCatSheaf.2 (L j) 0) q) :=
    isInvertible_update L j _
  have h := intersectionNumber_eq_update_zeroPower_add k f i d hd L L j (fun _ _ ↦ rfl)
    (Iso.refl _)
  lia

/-- Replacing one entry of the family by its `n`-th tensor power multiplies the intersection
number by `n`. -/
theorem intersectionNumber_update_tensorPower (k : Type u) [Field k] {X Z : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [IsProper f] (i : Z ⟶ X) [IsClosedImmersion i] (d : ℕ)
    (hd : topologicalKrullDim Z ≤ (d : WithBot ℕ∞)) (L : Fin d → X.Modules)
    [∀ q, DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (L q)]
    (j : Fin d) (n : ℕ) :
    haveI : ∀ q, DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2
        (Function.update L j (tensorPower X.presheaf X.ringCatSheaf.2 (L j) (n : ℤ)) q) :=
      isInvertible_update L j _
    intersectionNumber k f i d hd
        (Function.update L j (tensorPower X.presheaf X.ringCatSheaf.2 (L j) (n : ℤ))) =
      n * intersectionNumber k f i d hd L := by
  have hupd : ∀ m : ℕ, ∀ q, DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2
      (Function.update L j (tensorPower X.presheaf X.ringCatSheaf.2 (L j) (m : ℤ)) q) :=
    fun m ↦ isInvertible_update L j _
  have hsucc : ∀ m : ℕ,
      intersectionNumber k f i d hd
          (Function.update L j
            (tensorPower X.presheaf X.ringCatSheaf.2 (L j) ((m + 1 : ℕ) : ℤ)))
        = intersectionNumber k f i d hd
            (Function.update L j (tensorPower X.presheaf X.ringCatSheaf.2 (L j) (m : ℤ))) +
          intersectionNumber k f i d hd L := by
    intro m
    refine intersectionNumber_tensor k f i d hd j
      (Function.update L j
        (tensorPower X.presheaf X.ringCatSheaf.2 (L j) ((m + 1 : ℕ) : ℤ)))
      (Function.update L j (tensorPower X.presheaf X.ringCatSheaf.2 (L j) (m : ℤ))) L
      (fun q hq ↦ (Function.update_of_ne hq _ _).trans (Function.update_of_ne hq _ _).symm)
      (fun q hq ↦ (Function.update_of_ne hq _ _).symm)
      (eqToIso (Function.update_self j _ L) ≪≫
        eqToIso (congrArg (tensorPower X.presheaf X.ringCatSheaf.2 (L j))
          (show ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 by push_cast; ring)) ≪≫
        (tensorPowerSuccIso X.presheaf X.ringCatSheaf.2 (L j) (m : ℤ)).symm ≪≫
        eqToIso (congrArg
          (fun A : X.Modules ↦ ((DCAG.SheafOfModules.Tensor.sheafTensor
            ⟨X.presheaf, Presheaf.isSheaf_of_isSheaf_comp _ X.presheaf
              (forget₂ CommRingCat RingCat) X.ringCatSheaf.2⟩).obj A).obj (L j))
          (Function.update_self j _ L).symm))
  induction n with
  | zero => simpa using intersectionNumber_update_tensorPower_zero k f i d hd L j
  | succ m ih => rw [hsucc m, ih]; push_cast; ring

/-! ### Positivity for ample modules -/

/-- For an ample invertible `𝓛` on a scheme `X` proper over a field and an integral closed subscheme
`W` of dimension `d + 1`, a power `𝓛^{⊗ n}|_W` with `n ≥ 1` is `𝒪_W(D)` for an effective Cartier
divisor `D ⊆ W` of dimension `d`. -/
private theorem exists_effectiveCartierDivisor_of_isAmple (k : Type u) [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [IsProper f] {W : Scheme.{u}} (i : W ⟶ X) [IsClosedImmersion i]
    [IsIntegral W] {d : ℕ} (hdim : topologicalKrullDim W = ((d + 1 : ℕ) : WithBot ℕ∞))
    (L : X.Modules) [DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]
    (hL : Scheme.Modules.IsAmple X L) :
    ∃ (n : ℕ) (D : W.IdealSheafData), 1 ≤ n ∧ DCAG.Divisors.IsEffectiveCartierDivisor D ∧
      topologicalKrullDim D.subscheme = (d : WithBot ℕ∞) ∧
      Nonempty ((Scheme.Modules.pullback i).obj
        (tensorPower X.presheaf X.ringCatSheaf.2 L (n : ℤ)) ≅
          (DCAG.Divisors.invertibleSheaf D : W.Modules)) := by
  have hM : Scheme.Modules.IsAmple W ((Scheme.Modules.pullback i).obj L) :=
    DCAG.PowerFamilyBridge.modulesIsAmple_of_isAmple _ _
      (DCAG.SectionExtension.isAmple_pullbackModule i L
        (DCAG.PowerFamilyBridge.isAmple_of_modulesIsAmple X L hL)
        (Or.inl ⟨inferInstance, inferInstance⟩))
  obtain ⟨n, D, hn, hD, hne, ⟨e⟩⟩ :=
    exists_effectiveCartierDivisor_tensorPower_of_isAmple k (i ≫ f)
      (by rw [hdim]; exact_mod_cast Nat.succ_pos d) ((Scheme.Modules.pullback i).obj L) hM
  exact ⟨n, D, hn, hD,
    topologicalKrullDim_subscheme_of_isEffectiveCartierDivisor k (i ≫ f) D hD hdim,
    ⟨Scheme.Modules.pullbackTensorPowerIso i L n ≪≫ e⟩⟩

/-- The inductive step for [Stacks, Tag 0BEV]: positivity on an integral closed subscheme of
dimension `d + 1`, from positivity on the closed subschemes of dimension `d`. -/
private theorem intersectionNumber_pos_of_isIntegral (k : Type u) [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [IsProper f] {d : ℕ} {W : Scheme.{u}} (i : W ⟶ X) [IsClosedImmersion i]
    [IsIntegral W] (hdim : topologicalKrullDim W = ((d + 1 : ℕ) : WithBot ℕ∞))
    (L : Fin (d + 1) → X.Modules)
    [∀ j, DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (L j)]
    (hL : ∀ j, Scheme.Modules.IsAmple X (L j))
    (ih : ∀ {Z : Scheme.{u}} (j : Z ⟶ X) [IsClosedImmersion j]
      (hZ : topologicalKrullDim Z = (d : WithBot ℕ∞)),
      0 < intersectionNumber k f j d hZ.le fun t : Fin d ↦ L t.succ) :
    0 < intersectionNumber k f i (d + 1) hdim.le L := by
  obtain ⟨n, D, hn, _, hDdim, ⟨e⟩⟩ :=
    exists_effectiveCartierDivisor_of_isAmple k f i hdim (L 0) (hL 0)
  set N : Fin (d + 1) → X.Modules :=
    Function.update L 0 (tensorPower X.presheaf X.ringCatSheaf.2 (L 0) (n : ℤ))
  have : ∀ q, DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (N q) :=
    isInvertible_update L 0 _
  have hN : (fun t : Fin d ↦ N t.succ) = fun t : Fin d ↦ L t.succ :=
    funext fun t ↦ Function.update_of_ne (Fin.succ_ne_zero t) _ _
  have hcut := intersectionNumber_eq_of_isEffectiveCartierDivisor k f i d hdim.le N D hDdim.le
    (eqToIso (congrArg (Scheme.Modules.pullback i).obj
      (Function.update_self (0 : Fin (d + 1)) _ L)) ≪≫ e)
  have hpos : 0 < intersectionNumber k f i (d + 1) hdim.le N := by
    rw [hcut]
    simpa only [hN] using ih (D.subschemeι ≫ i) hDdim
  rw [intersectionNumber_update_tensorPower k f i (d + 1) hdim.le L 0 n] at hpos
  exact (mul_pos_iff_of_pos_left (show (0 : ℤ) < (n : ℤ) by exact_mod_cast hn)).mp hpos

/-- Let `i : Z ⟶ X` be a closed subscheme of dimension `d` of a scheme proper over a field, and let
`𝓛_1, …, 𝓛_d` be ample invertible `𝒪_X`-modules. Then their intersection number on `Z` is positive.
The proof is by induction on `d`, for all closed subschemes of `X` at once. -/
private theorem intersectionNumber_pos_of_forall_isAmple (k : Type u) [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [IsProper f] (d : ℕ) {Z : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]
    (hdim : topologicalKrullDim Z = (d : WithBot ℕ∞)) (L : Fin d → X.Modules)
    [∀ j, DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (L j)]
    (hL : ∀ j, Scheme.Modules.IsAmple X (L j)) :
    0 < intersectionNumber k f i d hdim.le L := by
  induction d generalizing Z with
  | zero => exact intersectionNumber_pos_of_topologicalKrullDim_eq_zero k f i hdim L
  | succ d ih =>
    refine intersectionNumber_pos_of_pos_topDimComponents k f i (d + 1) hdim L fun W ↦ ?_
    have : IsIntegral W.1.subscheme := W.2.1
    have hdimW : topologicalKrullDim W.1.subscheme = ((d + 1 : ℕ) : WithBot ℕ∞) := by
      refine W.2.2.2.trans ?_
      rwa [DCAG.Chow.supp_pushforwardStructureSheaf i, topologicalKrullDim_range_eq i]
    exact intersectionNumber_pos_of_isIntegral k f W.1.subschemeι hdimW L hL
      fun j _ hZ ↦ ih j hZ (fun t ↦ L t.succ) fun t ↦ hL t.succ

/-- **[Stacks, Tag 0BEV]** Let `k` be a field, let `X` be a scheme proper over `k`, let `i : Z ⟶ X`
be a closed subscheme of dimension `d` and let `𝓛_1, …, 𝓛_d` be ample invertible `𝒪_X`-modules. Then
the intersection number `(𝓛_1 ⋯ 𝓛_d · Z)` is positive. -/
@[stacks 0BEV]
theorem intersectionNumber_pos (k : Type u) [Field k] {X Z : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [IsProper f] (i : Z ⟶ X) [IsClosedImmersion i] (d : ℕ)
    (hdim : topologicalKrullDim Z = (d : WithBot ℕ∞)) (L : Fin d → X.Modules)
    [∀ j, DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (L j)]
    (hL : ∀ j, Scheme.Modules.IsAmple X (L j)) :
    0 < intersectionNumber k f i d hdim.le L :=
  intersectionNumber_pos_of_forall_isAmple k f d i hdim L hL

end AlgebraicGeometry
