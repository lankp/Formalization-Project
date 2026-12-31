/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/TwistedSheaf/EmbeddedPointStep.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import Preliminaries.HomologicalAlgebra.Homology.ShortComplex.ShortExact
public import SchemeTheory.CohomologyOfSchemes.CoherentDevissage.Support
public import SchemeTheory.Divisors.CoherentSubquotients.NowhereDense
public import SchemeTheory.Divisors.TwistedSheaf.Exactness
public import SchemeTheory.Divisors.TwistedSheaf.NowhereDenseDrop
public import SchemeTheory.Varieties.EulerCharDirectSum.Basic
public import SchemeTheory.Varieties.TwistedSheaf.ZeroDimensionalTensor

/-!
# The first difference of the Euler characteristic of twists

For a coherent sheaf `𝒢` on a proper scheme over a field and invertible sheaves `𝓛ᵢ`, the first
difference of `χ(𝒢 ⊗ 𝓛^n)` in the direction `i` is `χ(𝒢₁ ⊗ 𝓛^n) - χ(𝒢₂ ⊗ 𝓛^n)` with coherent
sheaves of smaller support.

## Main definitions

* `AlgebraicGeometry.IsTwistDifferenceStep`: this statement, for the sheaves with a given property.
* `AlgebraicGeometry.biprodModules`: the direct sum of two modules.

## Main results

* `AlgebraicGeometry.supp_subset_union_of_shortExact`: the support of an extension.
* `AlgebraicGeometry.eulerCharacteristic_twistedSheaf_biprodModules`: `χ` of the twists of a direct
  sum is the sum.
* `AlgebraicGeometry.isTwistDifferenceStep_of_hasNoEmbeddedAssociatedPoints`: the statement holds
  for all sheaves if it does for those without embedded associated points.
* `AlgebraicGeometry.exists_eulerPolynomial_twistedSheaf_of_hasNoEmbeddedAssociatedPointsStep`:
  then `χ(𝒢 ⊗ 𝓛^n)` is a polynomial in `n`.

## References

* [Stacks Project, Tag 0BEM](https://stacks.math.columbia.edu/tag/0BEM)
* [Stacks Project, Tag 02OL](https://stacks.math.columbia.edu/tag/02OL)
* [Stacks Project, Tag 02OM](https://stacks.math.columbia.edu/tag/02OM)
* [Stacks Project, Tag 02O6](https://stacks.math.columbia.edu/tag/02O6)
* [Stacks Project, Tag 02P2](https://stacks.math.columbia.edu/tag/02P2)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Topology TopologicalSpace
open scoped ZeroObject
open DCAG.SheafOfModules.TensorSheafification

universe u

namespace AlgebraicGeometry

/-! ### Supports of short exact sequences and biproducts -/

/-- The support of the middle term of a short exact sequence lies in the union of the supports of
the outer terms. -/
theorem supp_subset_union_of_shortExact {X : Scheme.{u}} (S : ShortComplex X.Modules)
    (hS : S.ShortExact) :
    SheafOfModules.supp S.X₂ ⊆ SheafOfModules.supp S.X₁ ∪ SheafOfModules.supp S.X₃ := by
  intro x hx
  by_contra hxU
  have hex := (AlgebraicGeometry.SheafOfModules.exact_iff_stalkShortComplex_exact
    X.ringCatSheaf S).mp hS.exact x
  have h1 : ∀ a : (AlgebraicGeometry.SheafOfModules.stalkShortComplex X.ringCatSheaf S x).X₁,
      a = 0 := fun a ↦ by by_contra ha; exact hxU (Or.inl ⟨a, ha⟩)
  have h3 : ∀ a : (AlgebraicGeometry.SheafOfModules.stalkShortComplex X.ringCatSheaf S x).X₃,
      a = 0 := fun a ↦ by by_contra ha; exact hxU (Or.inr ⟨a, ha⟩)
  obtain ⟨a, ha⟩ := hx
  obtain ⟨b, hb⟩ := (ShortComplex.ab_exact_iff _).mp hex a (h3 _)
  exact ha (hb.symm.trans (by rw [h1 b]; exact map_zero _))

/-- If `S = S'`, a set whose trace on `S` is nowhere dense has a nowhere dense trace on `S'`. -/
theorem isNowhereDense_preimage_val_congr {Y : Type*} [TopologicalSpace Y] {S S' : Set Y}
    (h : S = S') {T : Set Y}
    (hnd : IsNowhereDense ((Subtype.val : ↥S → Y) ⁻¹' T)) :
    IsNowhereDense ((Subtype.val : ↥S' → Y) ⁻¹' T) := by
  subst h; exact hnd

/-- The biproduct of two modules on a scheme. -/
noncomputable abbrev biprodModules {X : Scheme.{u}} (A B : X.Modules) : X.Modules := A ⊞ B

/-- The support of a biproduct lies in the union of the supports. -/
theorem supp_biprodModules_subset {X : Scheme.{u}} (A B : X.Modules) :
    SheafOfModules.supp (biprodModules A B) ⊆
      SheafOfModules.supp A ∪ SheafOfModules.supp B :=
  supp_subset_union_of_shortExact (biprodShortComplex A B)
    (biprodShortComplexSplitting A B).shortExact

/-- Coherence of a biproduct, with the coherence of the summands taken as explicit arguments. -/
theorem isCoherent_biprodModules {X : Scheme.{u}} (A B : X.Modules)
    (hA : SheafOfModules.IsCoherent A) (hB : SheafOfModules.IsCoherent B) :
    SheafOfModules.IsCoherent (biprodModules A B) :=
  SheafOfModules.isCoherent_biprod A B hA hB

/-! ### The inductive step, and the removal of embedded associated points -/

/-- The biproduct of two sheaves supported on nowhere dense parts of `Supp G` is again so. -/
private theorem supp_biprodModules_subset_and_isNowhereDense {X : Scheme.{u}}
    {G A B : X.Modules} (hA : SheafOfModules.supp A ⊆ SheafOfModules.supp G)
    (hB : SheafOfModules.supp B ⊆ SheafOfModules.supp G)
    (hndA : IsNowhereDense ((Subtype.val : SheafOfModules.supp G → X) ⁻¹' SheafOfModules.supp A))
    (hndB : IsNowhereDense ((Subtype.val : SheafOfModules.supp G → X) ⁻¹' SheafOfModules.supp B)) :
    SheafOfModules.supp (biprodModules A B) ⊆ SheafOfModules.supp G ∧
      IsNowhereDense ((Subtype.val : SheafOfModules.supp G → X) ⁻¹'
        SheafOfModules.supp (biprodModules A B)) :=
  ⟨(supp_biprodModules_subset A B).trans (Set.union_subset hA hB),
    (hndA.union hndB).mono (by
      rw [← Set.preimage_union]; exact Set.preimage_mono (supp_biprodModules_subset A B))⟩

section

variable (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) {r : ℕ}
  (L : Fin r → X.Modules)
  [∀ i, DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (L i)]

/-- The Euler characteristic of twists is additive over a biproduct. -/
theorem eulerCharacteristic_twistedSheaf_biprodModules [IsProper f]
    (A B : X.Modules) (hA : SheafOfModules.IsCoherent A) (hB : SheafOfModules.IsCoherent B)
    (n : Fin r → ℤ) :
    @eulerCharacteristic k _ X f _ (twistedSheaf (biprodModules A B) L n)
        (@twistedSheaf_isCoherent X r _ L _ (isCoherent_biprodModules A B hA hB) n)
      = @eulerCharacteristic k _ X f _ (twistedSheaf A L n)
          (@twistedSheaf_isCoherent X r A L _ hA n)
        + @eulerCharacteristic k _ X f _ (twistedSheaf B L n)
            (@twistedSheaf_isCoherent X r B L _ hB n) :=
  eulerCharacteristic_twistedSheaf_add_of_shortExact k f L
    (biprodShortComplexSplitting A B).shortExact hA (isCoherent_biprodModules A B hA hB) hB n

/-- The inductive step of the proof that Euler characteristics of twists are polynomial
([Stacks, Tag 0BEM]), for the coherent sheaves satisfying `P`: for `𝒢` with `P` and support of
positive dimension and each `i`, there are two coherent sheaves with support nowhere dense in
`Supp 𝒢` whose twisted Euler characteristics have as difference the first difference in the
direction `i` of those of `𝒢`. -/
def IsTwistDifferenceStep [IsProper f] (P : X.Modules → Prop) : Prop :=
  ∀ (G : X.Modules) (hG : SheafOfModules.IsCoherent G), P G → natDimSupp G ≠ 0 →
    ∀ i : Fin r,
    ∃ (G₁ G₂ : X.Modules) (hG₁ : SheafOfModules.IsCoherent G₁)
      (hG₂ : SheafOfModules.IsCoherent G₂),
      SheafOfModules.supp G₁ ⊆ SheafOfModules.supp G ∧
      IsNowhereDense ((Subtype.val : SheafOfModules.supp G → X) ⁻¹'
        SheafOfModules.supp G₁) ∧
      SheafOfModules.supp G₂ ⊆ SheafOfModules.supp G ∧
      IsNowhereDense ((Subtype.val : SheafOfModules.supp G → X) ⁻¹'
        SheafOfModules.supp G₂) ∧
      ∀ n : Fin r → ℤ,
        (@eulerCharacteristic k _ X f _ (twistedSheaf G L (Function.update n i (n i + 1)))
            (@twistedSheaf_isCoherent X r G L _ hG _) : ℚ)
          - (@eulerCharacteristic k _ X f _ (twistedSheaf G L n)
              (@twistedSheaf_isCoherent X r G L _ hG n) : ℚ)
          = (@eulerCharacteristic k _ X f _ (twistedSheaf G₁ L n)
              (@twistedSheaf_isCoherent X r G₁ L _ hG₁ n) : ℚ)
            - (@eulerCharacteristic k _ X f _ (twistedSheaf G₂ L n)
                (@twistedSheaf_isCoherent X r G₂ L _ hG₂ n) : ℚ)

omit [∀ i, DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (L i)] in
/-- The tensor product of a sheaf with `𝓛ᵢ` is supported in the support of the sheaf. -/
private theorem supp_tensorSheaf_subset (K : X.Modules) (i : Fin r) :
    SheafOfModules.supp (((DCAG.SheafOfModules.Tensor.sheafTensor ⟨X.presheaf,
      Presheaf.isSheaf_of_isSheaf_comp _ X.presheaf (forget₂ CommRingCat RingCat)
        X.ringCatSheaf.2⟩).obj K).obj (L i) : X.Modules) ⊆ SheafOfModules.supp K := fun y hy ↦ by
  by_contra hyK
  exact notMem_supp_tensorSheaf_of_notMem_supp K (L i) hyK hy

/-- Let `0 → 𝒦 → 𝒢 → 𝒬 → 0` be an exact sequence of coherent sheaves. If the first difference in the
direction `i` of the twisted Euler characteristics of `𝒬` is that of `𝒬₁` minus that of `𝒬₂`, then
the first difference for `𝒢` is that of `𝒦 ⊗ 𝓛ᵢ ⊕ 𝒬₁` minus that of `𝒦 ⊕ 𝒬₂`. -/
private theorem eulerCharacteristic_twistedSheaf_update_sub_of_shortExact [IsProper f]
    {S : ShortComplex X.Modules} (hS : S.ShortExact) (h₁ : SheafOfModules.IsCoherent S.X₁)
    (h₂ : SheafOfModules.IsCoherent S.X₂) (h₃ : SheafOfModules.IsCoherent S.X₃)
    {Q₁ Q₂ : X.Modules} (hQ₁ : SheafOfModules.IsCoherent Q₁) (hQ₂ : SheafOfModules.IsCoherent Q₂)
    (i : Fin r) (n : Fin r → ℤ)
    (hid : (@eulerCharacteristic k _ X f _ (twistedSheaf S.X₃ L (Function.update n i (n i + 1)))
          (@twistedSheaf_isCoherent X r _ L _ h₃ _) : ℚ) -
        @eulerCharacteristic k _ X f _ (twistedSheaf S.X₃ L n)
          (@twistedSheaf_isCoherent X r _ L _ h₃ n) =
      (@eulerCharacteristic k _ X f _ (twistedSheaf Q₁ L n)
          (@twistedSheaf_isCoherent X r Q₁ L _ hQ₁ n) : ℚ) -
        @eulerCharacteristic k _ X f _ (twistedSheaf Q₂ L n)
          (@twistedSheaf_isCoherent X r Q₂ L _ hQ₂ n)) :
    (@eulerCharacteristic k _ X f _ (twistedSheaf S.X₂ L (Function.update n i (n i + 1)))
          (@twistedSheaf_isCoherent X r _ L _ h₂ _) : ℚ) -
        @eulerCharacteristic k _ X f _ (twistedSheaf S.X₂ L n)
          (@twistedSheaf_isCoherent X r _ L _ h₂ n) =
      (@eulerCharacteristic k _ X f _ (twistedSheaf (biprodModules _ Q₁) L n)
          (@twistedSheaf_isCoherent X r _ L _ (isCoherent_biprodModules _ Q₁
            (isCoherent_tensorSheaf_invertible L S.X₁ h₁ i) hQ₁) n) : ℚ) -
        @eulerCharacteristic k _ X f _ (twistedSheaf (biprodModules S.X₁ Q₂) L n)
          (@twistedSheaf_isCoherent X r _ L _ (isCoherent_biprodModules S.X₁ Q₂ h₁ hQ₂) n) := by
  have addU := eulerCharacteristic_twistedSheaf_add_of_shortExact k f L hS h₁ h₂ h₃
    (Function.update n i (n i + 1))
  have addN := eulerCharacteristic_twistedSheaf_add_of_shortExact k f L hS h₁ h₂ h₃ n
  have updK := eulerCharacteristic_twistedSheaf_update_eq k f L S.X₁ h₁ n i
  have b₁ := eulerCharacteristic_twistedSheaf_biprodModules k f L _ Q₁
    (isCoherent_tensorSheaf_invertible L S.X₁ h₁ i) hQ₁ n
  have b₂ := eulerCharacteristic_twistedSheaf_biprodModules k f L S.X₁ Q₂ h₁ hQ₂ n
  norm_cast at hid ⊢
  linarith

open DCAG.AlgebraicGeometry.CoherentSubquotients in
/-- If the inductive step `IsTwistDifferenceStep` holds for the coherent sheaves without embedded
associated points that satisfy `Q`, then it holds for all that satisfy `Q`, when `Q` depends on the
support only. -/
theorem isTwistDifferenceStep_of_hasNoEmbeddedAssociatedPoints [IsProper f]
    {Q : X.Modules → Prop}
    (hQ : ∀ A B : X.Modules, SheafOfModules.supp A = SheafOfModules.supp B → Q B → Q A)
    (hstep : IsTwistDifferenceStep k f L (fun G ↦ Q G ∧ HasNoEmbeddedAssociatedPoints G)) :
    IsTwistDifferenceStep k f L Q := by
  intro G hG hQG hG0 i
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : IsNoetherian X := IsNoetherian.mk
  have : G.IsCoherent := hG
  obtain ⟨K, hK, hmax⟩ := exists_greatest_isNowhereDenseCoherentSubobject G
  have hKcoh : (K : X.Modules).IsCoherent := hK.1
  have hKsub : SheafOfModules.supp (K : X.Modules) ⊆ SheafOfModules.supp G :=
    DCAG.AlgebraicGeometry.CoherentDevissage.supp_subset_of_mono K.arrow
  have hQcoh := _root_.DCAG.SheafOfModules.isCoherent_cokernel K.arrow
  have hQsupp : SheafOfModules.supp (R := X.ringCatSheaf) (cokernel K.arrow)
      = SheafOfModules.supp (R := X.ringCatSheaf) G := supp_cokernel_eq G K hK
  have hQdim : natDimSupp (cokernel K.arrow) = natDimSupp G :=
    congrArg (fun S : Set X ↦ ((topologicalKrullDim S).unbotD 0).toNat) hQsupp
  obtain ⟨Q₁, Q₂, hQ₁, hQ₂, hs₁, hnd₁, hs₂, hnd₂, hid⟩ :=
    hstep (cokernel K.arrow) hQcoh ⟨hQ _ _ hQsupp hQG,
      cokernel_hasNoEmbeddedAssociatedPoints G K hK hmax⟩ (hQdim ▸ hG0) i
  have hKL := supp_tensorSheaf_subset L (K : X.Modules) i
  obtain ⟨hsub₁, hndb₁⟩ := supp_biprodModules_subset_and_isNowhereDense (hKL.trans hKsub)
    (hs₁.trans hQsupp.subset) (.mono (Set.preimage_mono hKL) hK.2)
    (isNowhereDense_preimage_val_congr hQsupp hnd₁)
  obtain ⟨hsub₂, hndb₂⟩ := supp_biprodModules_subset_and_isNowhereDense hKsub
    (hs₂.trans hQsupp.subset) hK.2 (isNowhereDense_preimage_val_congr hQsupp hnd₂)
  exact ⟨_, _, isCoherent_biprodModules _ _
      (isCoherent_tensorSheaf_invertible L (K : X.Modules) hKcoh i) hQ₁,
    isCoherent_biprodModules _ _ hKcoh hQ₂, hsub₁, hndb₁, hsub₂, hndb₂, fun n ↦
    eulerCharacteristic_twistedSheaf_update_sub_of_shortExact k f L
      (ShortComplex.shortExact_mk_cokernel_π K.arrow) hKcoh hG hQcoh hQ₁ hQ₂ i n (hid n)⟩

/-- The inductive step for every coherent sheaf implies that the twisted Euler characteristics are
the values of a polynomial ([Stacks, Tag 0BEM]). -/
theorem exists_eulerPolynomial_twistedSheaf_of_isTwistDifferenceStep [IsProper f]
    (hstep : IsTwistDifferenceStep k f L (fun _ ↦ True))
    (F : X.Modules) (hF : SheafOfModules.IsCoherent F) :
    ∃ P : MvPolynomial (Fin r) ℚ,
      (P = 0 ∨ (P.totalDegree : WithBot ℕ∞) ≤
        topologicalKrullDim (SheafOfModules.supp F)) ∧
      ∀ n : Fin r → ℤ, MvPolynomial.eval (fun j ↦ (n j : ℚ)) P
        = (@eulerCharacteristic k _ X f _ (twistedSheaf F L n)
            (@twistedSheaf_isCoherent X r F L _ hF n) : ℚ) := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : IsNoetherian X := IsNoetherian.mk
  refine exists_eulerPolynomial_twistedSheaf_of_hstep k f L ?_ F hF
  intro G hG hG0 i
  obtain ⟨G₁, G₂, h1, h2, hs1, hnd1, hs2, hnd2, hid⟩ := hstep G hG trivial hG0 i
  exact ⟨G₁, G₂, h1, h2,
    natDimSupp_lt_natDimSupp_of_isNowhereDense k f G G₁ h1 hs1 hnd1 hG0,
    natDimSupp_lt_natDimSupp_of_isNowhereDense k f G G₂ h2 hs2 hnd2 hG0, hid⟩

/-- If the inductive step holds for the coherent sheaves without embedded associated points, then
the Euler characteristics of `ℱ ⊗ 𝓛_1^{⊗ n_1} ⊗ ⋯ ⊗ 𝓛_r^{⊗ n_r}`, for `ℱ` coherent on a proper
scheme over a field, are the values of a rational polynomial that is zero or of total degree at most
`dim Supp ℱ`. -/
theorem exists_eulerPolynomial_twistedSheaf_of_hasNoEmbeddedAssociatedPointsStep [IsProper f]
    (hstep : IsTwistDifferenceStep k f L HasNoEmbeddedAssociatedPoints)
    (F : X.Modules) (hF : SheafOfModules.IsCoherent F) :
    ∃ P : MvPolynomial (Fin r) ℚ,
      (P = 0 ∨ (P.totalDegree : WithBot ℕ∞) ≤
        topologicalKrullDim (SheafOfModules.supp F)) ∧
      ∀ n : Fin r → ℤ, MvPolynomial.eval (fun j ↦ (n j : ℚ)) P
        = (@eulerCharacteristic k _ X f _ (twistedSheaf F L n)
            (@twistedSheaf_isCoherent X r F L _ hF n) : ℚ) := by
  refine exists_eulerPolynomial_twistedSheaf_of_isTwistDifferenceStep k f L
    (isTwistDifferenceStep_of_hasNoEmbeddedAssociatedPoints k f L
      (Q := fun _ ↦ True) (fun _ _ _ _ ↦ trivial) ?_) F hF
  intro G hG h hG0 i
  exact hstep G hG h.2 hG0 i

end

end AlgebraicGeometry
