/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/DerivedComplete/CompleteKoszulPowers.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.CategoryTheory.Abelian.Projective.Resolution
public import Preliminaries.MoreOnAlgebra.Augmentation
public import Preliminaries.MoreOnAlgebra.Functoriality
public import Preliminaries.MoreOnAlgebra.Regular

/-!
# The inverse system of Koszul complexes on the powers of a sequence

Let `f_1, …, f_r` be elements of `A`. The Koszul complexes on `f_1^{n+1}, …, f_r^{n+1}` form an
inverse system. The map from the exponent `m + 1` to `n + 1` multiplies the `i`-th coordinate by
`f_i^{m-n}`. In degree zero its homology is the system of quotients `A / (f_1^{n+1}, …, f_r^{n+1})`,
compatibly with the maps from `A`.

## Main definitions

* `Koszul.powerTransition`: the maps of the system
* `Koszul.ofRing`: the map from `A` in degree zero to a Koszul complex

## Main results

* `koszulPowerComplexes_form_inverseSystem`: the statement above

## References

* [Stacks Project, Tag 0BKC](https://stacks.math.columbia.edu/tag/0BKC)
-/

@[expose] public section

open CategoryTheory
open scoped ExteriorAlgebra

universe u

namespace Koszul

variable {A : Type u} [CommRing A] {r : ℕ} (f : Fin r → A)

/-- The endomorphism of `A^r` that multiplies the `i`-th coordinate by `f_i^q`. -/
def powerScale (q : ℕ) : (Fin r → A) →ₗ[A] (Fin r → A) :=
  LinearMap.pi fun i ↦ f i ^ q • LinearMap.proj i

/-- The coordinates of `powerScale`. -/
theorem powerScale_apply (q : ℕ) (v : Fin r → A) (i : Fin r) :
    powerScale f q v i = f i ^ q * v i := rfl

/-- The linear form of `f^{n+1}` composed with `powerScale f (m - n)` is that of `f^{m+1}`. -/
private theorem seqDual_powerScale {m n : ℕ} (h : n ≤ m) :
    (seqDual (fun i ↦ f i ^ (n + 1))).comp (powerScale f (m - n)) =
      seqDual (fun i ↦ f i ^ (m + 1)) := by
  refine LinearMap.ext fun v ↦ ?_
  simp only [LinearMap.comp_apply, seqDual_apply, powerScale_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show m + 1 = m - n + (n + 1) by lia, pow_add]
  ring

private theorem powerScale_zero : powerScale f 0 = LinearMap.id := by
  ext v i
  simp [powerScale_apply]

private theorem powerScale_add (a b : ℕ) :
    powerScale f (a + b) = (powerScale f a).comp (powerScale f b) := by
  ext v i
  simp [powerScale_apply, pow_add, mul_assoc]

/-- The exterior powers of `powerScale` commute with the Koszul differentials. -/
private theorem d_comp_map_powerScale {m n : ℕ} (h : n ≤ m) (j : ℕ) :
    (d (seqDual fun i ↦ f i ^ (n + 1)) j).comp
        (exteriorPower.map (j + 1) (powerScale f (m - n))) =
      (exteriorPower.map j (powerScale f (m - n))).comp (d (seqDual fun i ↦ f i ^ (m + 1)) j) := by
  refine LinearMap.ext fun x ↦ Subtype.ext ?_
  change contraction _ (exteriorPower.map (j + 1) (powerScale f (m - n)) x).1 =
    (exteriorPower.map j (powerScale f (m - n)) (d _ j x)).1
  rw [exteriorPower.coe_map, exteriorPower.coe_map]
  exact (Koszul.exteriorMap_contraction _ _ _ (seqDual_powerScale f h) x.1).symm

/-- The map from the Koszul complex on `f^{m+1}` to that on `f^{n+1}`, for `n ≤ m`. It multiplies
the `i`-th coordinate by `f_i^{m-n}`. -/
@[ega "III 1.1.6" "partial"]
noncomputable def powerTransition (m n : ℕ) (h : n ≤ m) :
    seqComplex (fun i ↦ f i ^ (m + 1)) ⟶ seqComplex (fun i ↦ f i ^ (n + 1)) :=
  .mk (fun j ↦ ModuleCat.ofHom (exteriorPower.map j (powerScale f (m - n)))) (by
    rintro j j' rfl
    rw [seqComplex_d, seqComplex_d]
    exact ModuleCat.hom_ext (d_comp_map_powerScale f h j'))

private theorem powerTransition_ιMulti (m n : ℕ) (h : n ≤ m) (j : ℕ) (v : Fin j → Fin r → A) :
    (powerTransition f m n h).f j ⟨ExteriorAlgebra.ιMulti A j v, ιMulti_mem j v⟩ =
      ⟨ExteriorAlgebra.ιMulti A j (fun k i ↦ f i ^ (m - n) * v k i),
        ιMulti_mem j (fun k i ↦ f i ^ (m - n) * v k i)⟩ :=
  exteriorPower.map_apply_ιMulti (powerScale f (m - n)) v

private theorem powerTransition_id (n : ℕ) : powerTransition f n n le_rfl = 𝟙 _ := by
  refine HomologicalComplex.hom_ext _ _ fun j ↦ ModuleCat.hom_ext ?_
  change exteriorPower.map j (powerScale f (n - n)) = LinearMap.id
  rw [Nat.sub_self, powerScale_zero, exteriorPower.map_id]

private theorem powerTransition_comp (k m n : ℕ) (hkm : m ≤ k) (hmn : n ≤ m) :
    powerTransition f k m hkm ≫ powerTransition f m n hmn =
      powerTransition f k n (hmn.trans hkm) := by
  refine HomologicalComplex.hom_ext _ _ fun j ↦ ModuleCat.hom_ext ?_
  change (exteriorPower.map j (powerScale f (m - n))).comp
    (exteriorPower.map j (powerScale f (k - m))) = exteriorPower.map j (powerScale f (k - n))
  rw [← exteriorPower.map_comp, ← powerScale_add, show m - n + (k - m) = k - n by lia]

private theorem zeroEquiv_powerTransition (m n : ℕ) (h : n ≤ m) :
    (powerTransition f m n h).f 0 ≫ ModuleCat.ofHom (exteriorPower.zeroEquiv A _).toLinearMap =
      ModuleCat.ofHom (exteriorPower.zeroEquiv A (Fin r → A)).toLinearMap :=
  ModuleCat.hom_ext (exteriorPower.zeroEquiv_naturality (powerScale f (m - n)))

/-- The ideals `(f_1^{n+1}, …, f_r^{n+1})` decrease. -/
theorem span_range_pow_antitone {m n : ℕ} (h : n ≤ m) :
    Ideal.span (Set.range fun i ↦ f i ^ (m + 1)) ≤
      Ideal.span (Set.range fun i ↦ f i ^ (n + 1)) := by
  rw [Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  exact Ideal.mem_of_dvd _ (pow_dvd_pow (f i) (by lia)) (Ideal.subset_span ⟨i, rfl⟩)

/-- The map `A / (f_1^{m+1}, …, f_r^{m+1}) → A / (f_1^{n+1}, …, f_r^{n+1})`, for `n ≤ m`. -/
def powerQuotientTransition (m n : ℕ) (h : n ≤ m) :
    ModuleCat.of A (A ⧸ Ideal.span (Set.range fun i ↦ f i ^ (m + 1))) ⟶
      ModuleCat.of A (A ⧸ Ideal.span (Set.range fun i ↦ f i ^ (n + 1))) :=
  ModuleCat.ofHom (Submodule.factor (span_range_pow_antitone f h))

private theorem powerQuotientTransition_id (n : ℕ) :
    powerQuotientTransition f n n le_rfl = 𝟙 _ :=
  ModuleCat.hom_ext (Submodule.linearMap_qext _ rfl)

private theorem powerQuotientTransition_comp (k m n : ℕ) (hkm : m ≤ k) (hmn : n ≤ m) :
    powerQuotientTransition f k m hkm ≫ powerQuotientTransition f m n hmn =
      powerQuotientTransition f k n (hmn.trans hkm) := by
  refine ModuleCat.hom_ext (LinearMap.ext ?_)
  rintro ⟨a⟩
  rfl

private theorem mkQ_powerQuotientTransition (m n : ℕ) (h : n ≤ m) :
    ModuleCat.ofHom (Ideal.span (Set.range fun i ↦ f i ^ (m + 1))).mkQ ≫
        powerQuotientTransition f m n h =
      ModuleCat.ofHom (Ideal.span (Set.range fun i ↦ f i ^ (n + 1))).mkQ :=
  ModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl)

/-- The map from `A` in degree zero to the Koszul complex on `f`. -/
noncomputable def ofRing :
    (ChainComplex.single₀ (ModuleCat.{u} A)).obj (ModuleCat.of A A) ⟶ seqComplex f :=
  (ChainComplex.fromSingle₀Equiv (seqComplex f) (ModuleCat.of A A)).symm
    (ModuleCat.ofHom (exteriorPower.zeroEquiv A (Fin r → A)).symm.toLinearMap)

/-- The map `ofRing` in degree zero. -/
theorem ofRing_f_zero :
    (ofRing f).f 0 = ModuleCat.ofHom (exteriorPower.zeroEquiv A (Fin r → A)).symm.toLinearMap :=
  ChainComplex.fromSingle₀Equiv_symm_apply_f_zero _

private theorem ofRing_f_zero_apply (a : A) :
    (ofRing f).f 0 a = a • ⟨ExteriorAlgebra.ιMulti A 0 (fun i ↦ Fin.elim0 i),
      ιMulti_mem 0 (fun i ↦ Fin.elim0 i)⟩ := by
  rw [ofRing_f_zero]
  refine (LinearEquiv.symm_apply_eq _).2 (Eq.symm ?_)
  refine (map_smul (exteriorPower.zeroEquiv A (Fin r → A)) a
    (exteriorPower.ιMulti A 0 (fun i ↦ Fin.elim0 i))).trans ?_
  rw [exteriorPower.zeroEquiv_ιMulti, smul_eq_mul, mul_one]

/-- The maps from `A` are compatible with the maps of the system. -/
theorem ofRing_powerTransition (m n : ℕ) (h : n ≤ m) :
    ofRing (fun i ↦ f i ^ (m + 1)) ≫ powerTransition f m n h = ofRing (fun i ↦ f i ^ (n + 1)) := by
  apply (ChainComplex.fromSingle₀Equiv
    (seqComplex (fun i ↦ f i ^ (n + 1))) (ModuleCat.of A A)).injective
  change (ofRing (fun i ↦ f i ^ (m + 1))).f 0 ≫ (powerTransition f m n h).f 0 =
    (ofRing (fun i ↦ f i ^ (n + 1))).f 0
  rw [ofRing_f_zero, ofRing_f_zero]
  let e : ModuleCat.of A (⋀[A]^0 (Fin r → A)) ≅ ModuleCat.of A A :=
    (exteriorPower.zeroEquiv A (Fin r → A)).toModuleIso
  exact (Iso.inv_comp_eq e).2 ((Iso.eq_comp_inv e).2 (zeroEquiv_powerTransition f m n h))

/-- In degree zero, the homology of the system is the system of quotients of `A`. -/
theorem homologyZeroIso_powerTransition (m n : ℕ) (h : n ≤ m) :
    (homologyZeroIso (fun i ↦ f i ^ (m + 1))).inv ≫
        HomologicalComplex.homologyMap (powerTransition f m n h) 0 ≫
        (homologyZeroIso (fun i ↦ f i ^ (n + 1))).hom = powerQuotientTransition f m n h := by
  have hm := homologyZeroIso_fac (fun i ↦ f i ^ (m + 1))
  have hn := homologyZeroIso_fac (fun i ↦ f i ^ (n + 1))
  dsimp only at hm hn
  rw [Iso.inv_comp_eq, ← cancel_epi (seqComplex (fun i ↦ f i ^ (m + 1))).isoHomologyι₀.inv,
    ← cancel_epi ((seqComplex (fun i ↦ f i ^ (m + 1))).pOpcycles 0),
    ChainComplex.isoHomologyι₀_inv_naturality_assoc, HomologicalComplex.p_opcyclesMap_assoc, hn,
    reassoc_of% hm, ModuleCat.ofHom_comp, ModuleCat.ofHom_comp]
  refine ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ _) (zeroEquiv_powerTransition f m n h))).trans ?_
  exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (mkQ_powerQuotientTransition f m n h))).symm

/-- In degree zero, the homology of `ofRing` is the projection of `A` to its quotient. -/
theorem homologyZeroIso_ofRing :
    (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.down ℕ) 0 (ModuleCat.of A A)).inv ≫
        HomologicalComplex.homologyMap (ofRing f) 0 ≫ (homologyZeroIso f).hom =
      ModuleCat.ofHom (Ideal.span (Set.range f)).mkQ := by
  have hf := homologyZeroIso_fac f
  dsimp only at hf
  rw [← cancel_epi (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 0
    (ModuleCat.of A A)).hom, ← Category.assoc, singleZeroHomology_fac, Category.assoc,
    ChainComplex.isoHomologyι₀_inv_naturality_assoc, HomologicalComplex.p_opcyclesMap_assoc, hf,
    ofRing_f_zero, ModuleCat.ofHom_comp]
  let e : ModuleCat.of A (⋀[A]^0 (Fin r → A)) ≅ ModuleCat.of A A :=
    (exteriorPower.zeroEquiv A (Fin r → A)).toModuleIso
  exact (Iso.inv_hom_id_assoc e _).trans (Category.id_comp _).symm

end Koszul

/-- The Koszul complexes on `f_1^{n+1}, …, f_r^{n+1}` form an inverse system. The map from
`m + 1` to `n + 1` multiplies the `i`-th coordinate by `f_i^{m-n}`. The system is compatible with
the maps from `A`, and in degree zero its homology is the system of quotients
`A / (f_1^{n+1}, …, f_r^{n+1})`. See also [SGA, 2 II Lemma9]. -/
@[stacks 0BKC]
theorem koszulPowerComplexes_form_inverseSystem
    {A : Type u} [CommRing A] {r : ℕ} (f : Fin r → A) :
    let K : ℕ → ChainComplex (ModuleCat.{u} A) ℕ := fun n ↦
      Koszul.seqComplex (fun i ↦ f i ^ (n + 1))
    let Q : ℕ → ModuleCat.{u} A := fun n ↦
      ModuleCat.of A (A ⧸ Ideal.span (Set.range fun i ↦ f i ^ (n + 1)))
    ∃ (τ : ∀ (m n : ℕ), n ≤ m → (K m ⟶ K n))
      (σ : ∀ (m n : ℕ), n ≤ m → (Q m ⟶ Q n))
      (e : ∀ n, (K n).homology 0 ≅ Q n)
      (η : ∀ n, (ChainComplex.single₀ (ModuleCat.{u} A)).obj (ModuleCat.of A A) ⟶ K n),
      (∀ n, τ n n (le_refl n) = 𝟙 (K n)) ∧
      (∀ (k m n : ℕ) (hkm : m ≤ k) (hmn : n ≤ m),
        τ k m hkm ≫ τ m n hmn = τ k n (hmn.trans hkm)) ∧
      (∀ n, σ n n (le_refl n) = 𝟙 (Q n)) ∧
      (∀ (k m n : ℕ) (hkm : m ≤ k) (hmn : n ≤ m),
        σ k m hkm ≫ σ m n hmn = σ k n (hmn.trans hkm)) ∧
      (∀ (m n : ℕ) (hmn : n ≤ m) (j : ℕ) (v : Fin j → Fin r → A),
        (τ m n hmn).f j
            ⟨ExteriorAlgebra.ιMulti A j v, Koszul.ιMulti_mem j v⟩ =
          ⟨ExteriorAlgebra.ιMulti A j
              (fun k i ↦ f i ^ (m - n) * v k i),
            Koszul.ιMulti_mem j (fun k i ↦ f i ^ (m - n) * v k i)⟩) ∧
      (∀ (n : ℕ) (a : A),
        (η n).f 0 a =
          a • ⟨ExteriorAlgebra.ιMulti A 0 (fun i ↦ Fin.elim0 i),
            Koszul.ιMulti_mem 0 (fun i ↦ Fin.elim0 i)⟩) ∧
      (∀ (m n : ℕ) (hmn : n ≤ m), η m ≫ τ m n hmn = η n) ∧
      (∀ (m n : ℕ) (hmn : n ≤ m),
        ModuleCat.ofHom
              (Ideal.span (Set.range fun i ↦ f i ^ (m + 1))).mkQ ≫
            σ m n hmn =
          ModuleCat.ofHom
            (Ideal.span (Set.range fun i ↦ f i ^ (n + 1))).mkQ) ∧
      (∀ (m n : ℕ) (hmn : n ≤ m),
        (e m).inv ≫ HomologicalComplex.homologyMap (τ m n hmn) 0 ≫ (e n).hom =
          σ m n hmn) ∧
      ∀ n,
        (HomologicalComplex.singleObjHomologySelfIso
              (ComplexShape.down ℕ) 0 (ModuleCat.of A A)).inv ≫
            HomologicalComplex.homologyMap (η n) 0 ≫ (e n).hom =
          ModuleCat.ofHom
            (Ideal.span (Set.range fun i ↦ f i ^ (n + 1))).mkQ :=
  ⟨Koszul.powerTransition f, Koszul.powerQuotientTransition f,
    fun n ↦ Koszul.homologyZeroIso (fun i ↦ f i ^ (n + 1)),
    fun n ↦ Koszul.ofRing (fun i ↦ f i ^ (n + 1)),
    Koszul.powerTransition_id f, Koszul.powerTransition_comp f,
    Koszul.powerQuotientTransition_id f, Koszul.powerQuotientTransition_comp f,
    Koszul.powerTransition_ιMulti f, fun _ ↦ Koszul.ofRing_f_zero_apply _,
    Koszul.ofRing_powerTransition f, Koszul.mkQ_powerQuotientTransition f,
    Koszul.homologyZeroIso_powerTransition f,
    fun _ ↦ Koszul.homologyZeroIso_ofRing _⟩
