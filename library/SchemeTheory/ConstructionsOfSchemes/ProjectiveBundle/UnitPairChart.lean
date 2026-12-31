/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundle.CokernelChart
public import SchemeTheory.Schemes.Modules.UnitPair

/-!
# The projective bundle of a module with two generators

Let $R$ be the cokernel of the endomorphism of $\mathcal{O}_X \oplus \mathcal{O}_X$ given by a two
by two matrix $M$ of functions on $X$. A point of $\mathbf{P}(R)$ over a point $x$ is a nonzero
solution $(l_0, l_1)$, up to scalars, of $M(x) l = 0$, and $\mathbf{P}(R)$ is covered by the two
open subsets $l_0 \ne 0$ and $l_1 \ne 0$.

## Main definitions

* `DCAG.RelativeProj.generatorOpen`: the open subset where a generator does not vanish.

## Main results

* `DCAG.RelativeProj.exists_solution_of_subsingleton`: the coordinates of a point.
* `DCAG.RelativeProj.exists_isOpenImmersion_generatorOpen`: the two open subsets as schemes.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace DCAG.RelativeProj

variable {X T : Scheme.{u}}

/-- The splitting of $\mathcal{O}_X \oplus \mathcal{O}_X$ in which the first generator is `1`. -/
def UnitSplitting.unitPairInl : UnitSplitting (biprod.snd : Scheme.unitPair X ⟶ _) where
  σ := biprod.inl
  τ := biprod.fst
  σ' := biprod.inr
  hsplit := biprod.total
  hσu := biprod.inl_snd
  hστ := biprod.inl_fst
  hσ'τ := biprod.inr_fst
  hσ'u := biprod.inr_snd

/-- The splitting of $\mathcal{O}_X \oplus \mathcal{O}_X$ in which the second generator is `1`. -/
def UnitSplitting.unitPairInr : UnitSplitting (biprod.fst : Scheme.unitPair X ⟶ _) where
  σ := biprod.inr
  τ := biprod.snd
  σ' := biprod.inl
  hsplit := (add_comm _ _).trans biprod.total
  hσu := biprod.inr_fst
  hστ := biprod.inr_snd
  hσ'τ := biprod.inl_snd
  hσ'u := biprod.inl_fst

/-- The value of a relation on the quotient $(1, c)$. -/
theorem UnitSplitting.map_lift_comp_splitQuotientMap_unitPairInl (g : T ⟶ X)
    (c : PUnit.{u + 1} → Γ(T, ⊤)) (r s : Γ(X, ⊤)) :
    (Scheme.Modules.pullback g).map (biprod.lift (Scheme.unitScalar r) (Scheme.unitScalar s)) ≫
      UnitSplitting.unitPairInl.splitQuotientMap
      (UnitSplitting.ofCoordVector Scheme.freePUnitIso g c) =
    (Scheme.Modules.pullbackUnitIso g).hom ≫ Scheme.unitScalar
    (g.appTop r + g.appTop s * c PUnit.unit) := by
  rw [UnitSplitting.splitQuotientMap, Preadditive.comp_add, ← Functor.map_comp_assoc,
    ← Functor.map_comp_assoc, ofCoordVector_freePUnitIso]
  simp only [UnitSplitting.unitPairInl, biprod.lift_fst, biprod.lift_snd,
    Scheme.pullback_map_unitScalar, Category.assoc, Iso.inv_hom_id, Iso.inv_hom_id_assoc,
    Scheme.unitScalar_comp, Scheme.unitScalar_add, Preadditive.comp_add, Category.comp_id]

/-- The value of a relation on the quotient $(c, 1)$. -/
theorem UnitSplitting.map_lift_comp_splitQuotientMap_unitPairInr (g : T ⟶ X)
    (c : PUnit.{u + 1} → Γ(T, ⊤)) (r s : Γ(X, ⊤)) :
    (Scheme.Modules.pullback g).map (biprod.lift (Scheme.unitScalar r) (Scheme.unitScalar s)) ≫
      UnitSplitting.unitPairInr.splitQuotientMap
      (UnitSplitting.ofCoordVector Scheme.freePUnitIso g c) =
    (Scheme.Modules.pullbackUnitIso g).hom ≫ Scheme.unitScalar
    (g.appTop s + g.appTop r * c PUnit.unit) := by
  rw [UnitSplitting.splitQuotientMap, Preadditive.comp_add, ← Functor.map_comp_assoc,
    ← Functor.map_comp_assoc, ofCoordVector_freePUnitIso]
  simp only [UnitSplitting.unitPairInr, biprod.lift_fst, biprod.lift_snd,
    Scheme.pullback_map_unitScalar, Category.assoc, Iso.inv_hom_id, Iso.inv_hom_id_assoc,
    Scheme.unitScalar_comp, Scheme.unitScalar_add, Preadditive.comp_add, Category.comp_id]

/-- The relations in the chart where the first generator is `1`. -/
theorem UnitSplitting.unitPairInl_kills_iff (M : Matrix (Fin 2) (Fin 2) Γ(X, ⊤)) (g : T ⟶ X)
    (c : PUnit.{u + 1} → Γ(T, ⊤)) :
    UnitSplitting.unitPairInl.Kills Scheme.freePUnitIso
      (Scheme.unitPairMap M) g c ↔
      g.appTop (M 0 0) + g.appTop (M 0 1) * c PUnit.unit = 0 ∧
      g.appTop (M 1 0) + g.appTop (M 1 1) * c PUnit.unit = 0 := by
  rw [UnitSplitting.Kills, Scheme.Modules.pullback_map_biprod_comp_eq_zero_iff, Scheme.unitPairMap,
    biprod.inl_desc, biprod.inr_desc, UnitSplitting.map_lift_comp_splitQuotientMap_unitPairInl,
    UnitSplitting.map_lift_comp_splitQuotientMap_unitPairInl,
    Scheme.pullbackUnitIso_hom_comp_unitScalar_eq_zero_iff,
    Scheme.pullbackUnitIso_hom_comp_unitScalar_eq_zero_iff]

/-- The relations in the chart where the second generator is `1`. -/
theorem UnitSplitting.unitPairInr_kills_iff (M : Matrix (Fin 2) (Fin 2) Γ(X, ⊤)) (g : T ⟶ X)
    (c : PUnit.{u + 1} → Γ(T, ⊤)) :
    UnitSplitting.unitPairInr.Kills Scheme.freePUnitIso
      (Scheme.unitPairMap M) g c ↔
      g.appTop (M 0 1) + g.appTop (M 0 0) * c PUnit.unit = 0 ∧
      g.appTop (M 1 1) + g.appTop (M 1 0) * c PUnit.unit = 0 := by
  rw [UnitSplitting.Kills, Scheme.Modules.pullback_map_biprod_comp_eq_zero_iff, Scheme.unitPairMap,
    biprod.inl_desc, biprod.inr_desc, UnitSplitting.map_lift_comp_splitQuotientMap_unitPairInr,
    UnitSplitting.map_lift_comp_splitQuotientMap_unitPairInr,
    Scheme.pullbackUnitIso_hom_comp_unitScalar_eq_zero_iff,
    Scheme.pullbackUnitIso_hom_comp_unitScalar_eq_zero_iff]

section

variable {F : X.Modules} [F.IsQuasicoherent] {u u' : F ⟶ Scheme.unitModule X} [Epi u] [Epi u']
  (S : UnitSplitting u) (S' : UnitSplitting u')

/-- Where the first coordinate is `1` and the second one is a unit, the point is also in the
other chart. -/
theorem UnitSplitting.range_subset_splitQuotientComplement_of_isUnit (h' : S'.σ = S.σ')
    (f : T ⟶ projectiveBundle X F) (hf : Set.range f.base ⊆ splitQuotientComplement u)
    (h : IsUnit (S.splitCoordVector Scheme.freePUnitIso f hf PUnit.unit)) :
    Set.range f.base ⊆ splitQuotientComplement u' := by
  have h1 := S.map_σ'_comp_overQuotientMap f rfl hf
  have h2 : S.splitCoordMap f rfl hf = (Scheme.Modules.pullbackUnitIso _).hom ≫
      Scheme.unitScalar (S.splitCoordVector Scheme.freePUnitIso f hf PUnit.unit) := by
    rw [← ofCoordVector_freePUnitIso]
    exact UnitSplitting.coordVector_injective Scheme.freePUnitIso _ (by
      rw [UnitSplitting.coordVector_ofCoordVector, S.coordVector_splitCoordMap])
  obtain ⟨c, hc⟩ := h
  have : IsIso (Scheme.unitScalar (S.splitCoordVector Scheme.freePUnitIso f hf PUnit.unit)) :=
    ⟨Scheme.unitScalar ↑c⁻¹, by rw [← hc, Scheme.unitScalar_comp, Units.mul_inv,
      Scheme.unitScalar_one],
      by rw [← hc, Scheme.unitScalar_comp, Units.inv_mul, Scheme.unitScalar_one]⟩
  have h3 := (S.isIso_splitHyperplaneMap_iff f rfl).mpr hf
  rw [← S'.isIso_splitHyperplaneMap_iff f rfl, UnitSplitting.splitHyperplaneMap, h', h1, h2]
  infer_instance

/-- Every point of $\mathbf{P}(F)$ is in one of the two charts, where one of two generators of `F`
is `1`. -/
theorem UnitSplitting.mem_splitQuotientComplement_or_mem (h' : S'.σ = S.σ')
    (y : projectiveBundle X F) :
    y ∈ splitQuotientComplement u ∨ y ∈ splitQuotientComplement u' := by
  by_cases hy : y ∈ splitQuotientComplement u
  · exact Or.inl hy
  right
  obtain ⟨z, hz⟩ := not_not.mp hy
  let f := projectiveBundleMapOfEpi u
  let q := (tautologicalDatum F).overQuotientMap f rfl
  have hq : Epi q := (tautologicalDatum F).epi_overQuotientMap f rfl
  have h0 : (Scheme.Modules.pullback (f ≫ projectiveBundleToBase X F)).map S.σ ≫ q = 0 := by
    refine (map_comp_overQuotientMap_eq_zero_iff f rfl).mpr ?_
    have := pullback_map_eq_zero_of_comp_projectiveBundleMapOfEpi u S.σ S.hσu (𝟙 _)
    rwa [Category.id_comp] at this
  have h1 : q = (Scheme.Modules.pullback (f ≫ projectiveBundleToBase X F)).map u ≫
      S'.splitHyperplaneMap f rfl := by
    conv_lhs => rw [← Category.id_comp q, ← CategoryTheory.Functor.map_id, ← S.hsplit]
    rw [Functor.map_add, Preadditive.add_comp, Functor.map_comp, Functor.map_comp, Category.assoc,
      Category.assoc, h0, comp_zero, zero_add, UnitSplitting.splitHyperplaneMap, h']
  have h2 : Epi (S'.splitHyperplaneMap f rfl) := epi_of_epi_fac h1.symm
  have h3 : IsIso (S'.splitHyperplaneMap f rfl) := by
    have := isInvertible_tautologicalDatumTwist F
    have hL := (DCAG.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).mpr
      (AlgebraicGeometry.isInvertible_pullbackObj f (tautologicalDatumTwist F))
    have hU := DCAG.SheafOfModules.IsInvertible.toAlgebraicGeometry _ _ _
      (DCAG.SheafOfModules.isInvertible_unit X.presheaf X.ringCatSheaf.property)
    have hE := (DCAG.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).mpr
      (@AlgebraicGeometry.isInvertible_pullbackObj _ _ (f ≫ projectiveBundleToBase X F)
        (Scheme.unitModule X) hU)
    exact @DCAG.SheafOfModules.isIso_of_epi_of_isInvertible _ _ _
      (S'.splitHyperplaneMap f rfl) h2 hE hL
  exact (S'.isIso_splitHyperplaneMap_iff f rfl).mp h3 ⟨z, hz⟩

end

/-- The first projection is an epimorphism. -/
instance Scheme.epi_unitPair_fst : Epi (biprod.fst : Scheme.unitPair X ⟶ _) :=
  epi_of_epi_fac biprod.inl_fst

/-- The second projection is an epimorphism. -/
instance Scheme.epi_unitPair_snd : Epi (biprod.snd : Scheme.unitPair X ⟶ _) :=
  epi_of_epi_fac biprod.inr_snd

variable {R : X.Modules} [R.IsQuasicoherent] (v : Scheme.unitPair X ⟶ R) [Epi v]

/-- For a quotient $R$ of $\mathcal{O}_X \oplus \mathcal{O}_X$, the open subset of $\mathbf{P}(R)$
where the `i`-th generator does not vanish. -/
def generatorOpen (i : Fin 2) : (projectiveBundle X R).Opens :=
  match i with
  | 0 => projectiveBundleMapOfEpi v ⁻¹ᵁ splitQuotientComplement (biprod.snd : Scheme.unitPair X ⟶ _)
  | 1 => projectiveBundleMapOfEpi v ⁻¹ᵁ splitQuotientComplement (biprod.fst : Scheme.unitPair X ⟶ _)

variable (M : Matrix (Fin 2) (Fin 2) Γ(X, ⊤)) (w : Scheme.unitPairMap M ≫ v = 0)

include w in
/-- The coordinates of a point: a nonzero solution of the relations; the point is in the chart
of each coordinate which is a unit. -/
theorem exists_solution_of_subsingleton [Subsingleton T] [Nonempty T]
    (g : T ⟶ projectiveBundle X R) :
    ∃ l : Fin 2 → Γ(T, ⊤), (l 0 = 1 ∨ l 1 = 1) ∧
      (∀ i, (g ≫ projectiveBundleToBase X R).appTop (M i 0) * l 0 +
        (g ≫ projectiveBundleToBase X R).appTop (M i 1) * l 1 = 0) ∧
      ∀ i, IsUnit (l i) → Set.range g.base ⊆ generatorOpen v i := by
  let f := g ≫ projectiveBundleMapOfEpi v
  let t : T := Classical.arbitrary T
  have hr (U : (projectiveBundle X (Scheme.unitPair X)).Opens) (h : f.base t ∈ U) :
      Set.range f.base ⊆ U := by
    rintro _ ⟨s, rfl⟩
    rwa [Subsingleton.elim s t]
  have hr' (U : (projectiveBundle X (Scheme.unitPair X)).Opens) (h : Set.range f.base ⊆ U) :
      Set.range g.base ⊆ (projectiveBundleMapOfEpi v ⁻¹ᵁ U : (projectiveBundle X R).Opens) := by
    rintro _ ⟨s, rfl⟩
    exact h ⟨s, rfl⟩
  obtain h | h :=
    UnitSplitting.mem_splitQuotientComplement_or_mem UnitSplitting.unitPairInl
      UnitSplitting.unitPairInr rfl (f.base t)
  · have hf := hr _ h
    have hk := (UnitSplitting.unitPairInl_kills_iff M _ _).mp
      (UnitSplitting.kills_splitCoordVector UnitSplitting.unitPairInl Scheme.freePUnitIso v w g hf)
    refine ⟨![1, UnitSplitting.unitPairInl.splitCoordVector Scheme.freePUnitIso f hf PUnit.unit],
      Or.inl rfl, ?_, ?_⟩
    · refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
      · exact (congrArg (· + _) (mul_one _)).trans hk.1
      · exact (congrArg (· + _) (mul_one _)).trans hk.2
    · refine Fin.forall_fin_two.mpr ⟨fun _ ↦ hr' _ hf, fun hc ↦ hr' _ ?_⟩
      exact UnitSplitting.range_subset_splitQuotientComplement_of_isUnit UnitSplitting.unitPairInl
        UnitSplitting.unitPairInr rfl f hf hc
  · have hf := hr _ h
    have hk := (UnitSplitting.unitPairInr_kills_iff M _ _).mp
      (UnitSplitting.kills_splitCoordVector UnitSplitting.unitPairInr Scheme.freePUnitIso v w g hf)
    refine ⟨![UnitSplitting.unitPairInr.splitCoordVector Scheme.freePUnitIso f hf PUnit.unit, 1],
      Or.inr rfl, ?_, ?_⟩
    · refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
      · exact (congrArg _ (mul_one _)).trans ((add_comm _ _).trans hk.1)
      · exact (congrArg _ (mul_one _)).trans ((add_comm _ _).trans hk.2)
    · refine Fin.forall_fin_two.mpr ⟨fun hc ↦ hr' _ ?_, fun _ ↦ hr' _ hf⟩
      exact UnitSplitting.range_subset_splitQuotientComplement_of_isUnit UnitSplitting.unitPairInr
        UnitSplitting.unitPairInl rfl f hf hc

variable (hv : IsColimit (CokernelCofork.ofπ v w))

include w hv in
private theorem exists_isOpenImmersion_generatorOpen_zero (g : T ⟶ X) (l : Fin 2 → Γ(T, ⊤))
    (hl : l 0 = 1) (h : ∀ r, g.appTop (M r 0) * l 0 + g.appTop (M r 1) * l 1 = 0)
    (huniv : ∀ {T' : Scheme.{u}} (g' : T' ⟶ X) (l' : Fin 2 → Γ(T', ⊤)), l' 0 = 1 →
      (∀ r, g'.appTop (M r 0) * l' 0 + g'.appTop (M r 1) * l' 1 = 0) → ∃! k : T' ⟶ T, k ≫ g = g' ∧
      ∀ n, k.appTop (l n) = l' n) :
    ∃ m : T ⟶ projectiveBundle X R, IsOpenImmersion m ∧ m ≫ projectiveBundleToBase X R = g ∧
      Set.range m.base = generatorOpen v 0 := by
  have hh {T' : Scheme.{u}} (g' : T' ⟶ X) (l' : Fin 2 → Γ(T', ⊤)) (hl' : l' 0 = 1) (r : Fin 2) :
      g'.appTop (M r 0) * l' 0 + g'.appTop (M r 1) * l' 1 =
        g'.appTop (M r 0) + g'.appTop (M r 1) * l' 1 := by rw [hl', mul_one]
  obtain ⟨m, h1, h2, -, h3⟩ :=
    UnitSplitting.unitPairInl.exists_isOpenImmersion_of_universal Scheme.freePUnitIso v w hv g
      (fun _ ↦ l 1)
    ((UnitSplitting.unitPairInl_kills_iff _ _ _).mpr ⟨(hh g l hl 0).symm.trans (h 0),
      (hh g l hl 1).symm.trans (h 1)⟩)
    (fun g' c' hc' ↦ by
      have hc := (UnitSplitting.unitPairInl_kills_iff _ _ _).mp hc'
      let l' : Fin 2 → _ := ![1, c' PUnit.unit]
      obtain ⟨k, ⟨h1, h2⟩, h3⟩ := huniv g' l' rfl (Fin.forall_fin_two.mpr
        ⟨(hh g' l' rfl 0).trans hc.1, (hh g' l' rfl 1).trans hc.2⟩)
      refine ⟨k, ⟨h1, fun _ ↦ h2 1⟩,
        fun k' hk' ↦ h3 k' ⟨hk'.1, Fin.forall_fin_two.mpr ⟨?_, hk'.2 _⟩⟩⟩
      rw [hl, map_one]
      rfl)
  exact ⟨m, h1, h2, h3⟩

include w hv in
private theorem exists_isOpenImmersion_generatorOpen_one (g : T ⟶ X) (l : Fin 2 → Γ(T, ⊤))
    (hl : l 1 = 1) (h : ∀ r, g.appTop (M r 0) * l 0 + g.appTop (M r 1) * l 1 = 0)
    (huniv : ∀ {T' : Scheme.{u}} (g' : T' ⟶ X) (l' : Fin 2 → Γ(T', ⊤)), l' 1 = 1 →
      (∀ r, g'.appTop (M r 0) * l' 0 + g'.appTop (M r 1) * l' 1 = 0) → ∃! k : T' ⟶ T, k ≫ g = g' ∧
      ∀ n, k.appTop (l n) = l' n) :
    ∃ m : T ⟶ projectiveBundle X R, IsOpenImmersion m ∧ m ≫ projectiveBundleToBase X R = g ∧
      Set.range m.base = generatorOpen v 1 := by
  have hh {T' : Scheme.{u}} (g' : T' ⟶ X) (l' : Fin 2 → Γ(T', ⊤)) (hl' : l' 1 = 1) (r : Fin 2) :
      g'.appTop (M r 0) * l' 0 + g'.appTop (M r 1) * l' 1 =
        g'.appTop (M r 1) + g'.appTop (M r 0) * l' 0 := by rw [hl', mul_one, add_comm]
  obtain ⟨m, h1, h2, -, h3⟩ :=
    UnitSplitting.unitPairInr.exists_isOpenImmersion_of_universal Scheme.freePUnitIso v w hv g
      (fun _ ↦ l 0)
    ((UnitSplitting.unitPairInr_kills_iff _ _ _).mpr ⟨(hh g l hl 0).symm.trans (h 0),
      (hh g l hl 1).symm.trans (h 1)⟩)
    (fun g' c' hc' ↦ by
      have hc := (UnitSplitting.unitPairInr_kills_iff _ _ _).mp hc'
      let l' : Fin 2 → _ := ![c' PUnit.unit, 1]
      obtain ⟨k, ⟨h1, h2⟩, h3⟩ := huniv g' l' rfl (Fin.forall_fin_two.mpr
        ⟨(hh g' l' rfl 0).trans hc.1, (hh g' l' rfl 1).trans hc.2⟩)
      refine ⟨k, ⟨h1, fun _ ↦ h2 0⟩,
        fun k' hk' ↦ h3 k' ⟨hk'.1, Fin.forall_fin_two.mpr ⟨hk'.2 _, ?_⟩⟩⟩
      rw [hl, map_one]
      rfl)
  exact ⟨m, h1, h2, h3⟩

include w hv in
/-- **The charts of the projective bundle of a module with two generators.** Let `R` be the cokernel
of the endomorphism of $\mathcal{O}_X \oplus \mathcal{O}_X$ given by the matrix `M`. If the
`X`-scheme `T` with the functions `l 0` and `l 1` is universal for the relations and `l i = 1`, then
`T` is the open subscheme of $\mathbf{P}(R)$ where the `i`-th generator does not vanish. -/
theorem exists_isOpenImmersion_generatorOpen (i : Fin 2) (g : T ⟶ X) (l : Fin 2 → Γ(T, ⊤))
    (hl : l i = 1) (h : ∀ r, g.appTop (M r 0) * l 0 + g.appTop (M r 1) * l 1 = 0)
    (huniv : ∀ {T' : Scheme.{u}} (g' : T' ⟶ X) (l' : Fin 2 → Γ(T', ⊤)), l' i = 1 →
      (∀ r, g'.appTop (M r 0) * l' 0 + g'.appTop (M r 1) * l' 1 = 0) → ∃! k : T' ⟶ T, k ≫ g = g' ∧
      ∀ n, k.appTop (l n) = l' n) :
    ∃ m : T ⟶ projectiveBundle X R, IsOpenImmersion m ∧ m ≫ projectiveBundleToBase X R = g ∧
      Set.range m.base = generatorOpen v i := by
  obtain rfl | rfl : i = 0 ∨ i = 1 := by lia
  · exact exists_isOpenImmersion_generatorOpen_zero v M w hv g l hl h huniv
  · exact exists_isOpenImmersion_generatorOpen_one v M w hv g l hl h huniv

end DCAG.RelativeProj
