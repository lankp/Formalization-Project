/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/NormalizationBaseChange/UniversalProperty.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Restrict
public import SchemeTheory.Varieties.NormalizationBaseChange.Basic
public import SchemeTheory.MorphismsOfSchemes.NormalizationBaseChange.Reduction
public import SchemeTheory.MorphismsOfSchemes.Normalization.Affine
public import SchemeTheory.MorphismsOfSchemes.Normalization.Relative
public import SchemeTheory.PropertiesOfSchemes.Normal
public import Preliminaries.CommutativeAlgebra.IntegrallyClosed.Defs
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Schemes.ResidueFieldMapFromSpec

/-!
# The universal property of the normalization of a scheme

Let `X` be a scheme whose quasi-compact opens have finitely many irreducible components. A
morphism to `X` from a normal scheme each of whose irreducible components dominates an
irreducible component of `X` factors uniquely through the normalization of `X`.

## Main results

* `mem_nonZeroDivisors_iff_forall_notMem_minimalPrimes`: in a reduced ring the non-zerodivisors
  are exactly the elements avoiding every minimal prime.

## Implementation notes

The condition that every irreducible component of the source dominates an irreducible component
of the target is expressed by saying that the generic point of each component of the source maps
into `genericPoints` of the target.

The proof follows the source. One first reduces to a reduced target: a morphism from a reduced
scheme factors through the reduction (Tag 0356), the generic points are unchanged because the
closed immersion of the reduction is a homeomorphism, and the normalization of `X` is canonically
the normalization of its reduction — that last comparison is
`AlgebraicGeometry.Scheme.exists_normalizationScheme_iso_reduction` below, built from the
universal property of relative normalization (Tag 035I) after transporting the generic-point
residue spectrum along the homeomorphism.

For a reduced target the factorization is constructed affine-locally and glued. Over an affine
open `U = Spec A` of `X` the normalization is `Spec` of the integral closure `A'` of `A` in its
total ring of fractions (Tag 035P). An affine open `V = Spec B` of the source mapping into `U`
has `B` normal, hence reduced and integrally closed in its own total ring of fractions (Tag
034M); the generic-point hypothesis says every minimal prime of `B` contracts to a minimal prime
of `A`, so non-zerodivisors of `A` go to non-zerodivisors of `B` and the total rings of fractions
map. That carries `A'` into `B`. Uniqueness of the local lift is what lets the local pieces be
glued, and is also what gives global uniqueness.

## References

* [Stacks Project, Tag 035Q](https://stacks.math.columbia.edu/tag/035Q)
* [Stacks Project, Tag 035O](https://stacks.math.columbia.edu/tag/035O)
* [Stacks Project, Tag 035P](https://stacks.math.columbia.edu/tag/035P)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

/-! ### The ring-level lift into a normal ring -/

/-- A normal ring is integrally closed in its total ring of fractions, in the form used below:
an integral element of the total ring of fractions comes from the ring.  This is Tag 034M. -/
@[ega "IV 6.14.1.1" "(i)"]
theorem IsNormalRing.exists_algebraMap_eq_of_isIntegral {B : Type u} [CommRing B]
    (hB : IsNormalRing B) {x : FractionRing B} (hx : IsIntegral B x) :
    ∃ b : B, algebraMap B (FractionRing B) b = x :=
  letI := hB.isIntegrallyClosed
  IsIntegrallyClosed.isIntegral_iff.mp hx

/-! ### Non-zerodivisors in a reduced ring -/

/-- In a reduced ring the non-zerodivisors are exactly the elements lying in no minimal prime. -/
theorem mem_nonZeroDivisors_iff_forall_notMem_minimalPrimes
    {B : Type u} [CommRing B] [IsReduced B] (b : B) :
    b ∈ nonZeroDivisors B ↔ ∀ p ∈ minimalPrimes B, b ∉ p := by
  constructor
  · intro hb p hp hbp
    exact notMem_nonZeroDivisors_of_mem_mem_minimalPrimes hbp hp hb
  · intro hb
    rw [mem_nonZeroDivisors_iff_right]
    intro c hcb
    by_contra hne
    have hcnot : c ∉ sInf (minimalPrimes B) := by
      rw [Ideal.sInf_minimalPrimes]
      simpa [Ideal.radical_bot_of_isReduced] using hne
    have hcnot' : ¬ ∀ p ∈ minimalPrimes B, c ∈ p := by
      simpa only [Ideal.mem_sInf] using hcnot
    push Not at hcnot'
    obtain ⟨p, hp, hcp⟩ := hcnot'
    have hmul : c * b ∈ p := by rw [hcb]; exact p.zero_mem
    rcases hp.isPrime.mem_or_mem hmul with hcp' | hbp
    · exact hcp hcp'
    · exact hb p hp hbp

namespace AlgebraicGeometry

/-! ### Normalization of the reduction -/

/-- A morphism whose underlying map is a homeomorphism with isomorphisms on all residue fields
induces an isomorphism of generic-point residue spectra over it. -/
private theorem exists_genericPointResidueSpectrum_iso {X X' : Scheme.{u}} (α : X' ⟶ X)
    (e : X' ≃ₜ X) (he : ∀ x, α x = e x) (hres : ∀ x, IsIso (α.residueFieldMap x)) :
    ∃ E : Scheme.genericPointResidueSpectrum X' ≅ Scheme.genericPointResidueSpectrum X,
      E.hom ≫ Scheme.fromGenericPointResidueFields X =
        Scheme.fromGenericPointResidueFields X' ≫ α := by
  classical
  let pointMap : genericPoints X' → genericPoints X := fun ξ =>
    ⟨e ξ.1, mem_genericPoints_of_generalizingMap e.isOpenEmbedding.generalizingMap ξ.2⟩
  have pointMap_bijective : Function.Bijective pointMap := by
    constructor
    · intro ξ ζ h
      exact Subtype.ext (e.injective (congrArg Subtype.val h))
    · intro η
      refine ⟨⟨e.symm η.1,
        mem_genericPoints_of_generalizingMap e.symm.isOpenEmbedding.generalizingMap η.2⟩, ?_⟩
      exact Subtype.ext (e.apply_symm_apply η.1)
  let pointsEquiv : genericPoints X' ≃ genericPoints X :=
    Equiv.ofBijective pointMap pointMap_bijective
  let sourceFamily := fun ξ : genericPoints X' => Spec (.of (X'.residueField ξ.1))
  let targetFamily := fun η : genericPoints X => Spec (.of (X.residueField η.1))
  let reindex : Discrete (genericPoints X') ⥤ Discrete (genericPoints X) :=
    (Discrete.equivalence pointsEquiv).functor
  let reindexPointVal (ξ : genericPoints X') : genericPoints X :=
    (reindex.obj (Discrete.mk ξ)).as
  have pointMap_reindex (ξ : genericPoints X') : α ξ.1 = (reindexPointVal ξ).1 := he ξ.1
  let residueIso (ξ : genericPoints X') :
      X.residueField (reindexPointVal ξ).1 ≅ X'.residueField ξ.1 := by
    letI : IsIso (α.residueFieldMap ξ.1) := hres ξ.1
    exact (X.residueFieldCongr (pointMap_reindex ξ)).symm ≪≫ asIso (α.residueFieldMap ξ.1)
  let targetReindexed := fun ξ : genericPoints X' => targetFamily (reindexPointVal ξ)
  let targetDiagram := Discrete.functor targetFamily
  let targetReindexedDiagram := Discrete.functor targetReindexed
  let reindexNatIso : targetReindexedDiagram ≅ reindex ⋙ targetDiagram :=
    NatIso.ofComponents (fun _ => Iso.refl _) (by intros; rfl)
  let componentIso (ξ : genericPoints X') : sourceFamily ξ ≅ targetReindexed ξ :=
    Scheme.Spec.mapIso (residueIso ξ).op
  let eComponents := Limits.Sigma.mapIso componentIso
  let eReindexCoproduct := Limits.HasColimit.isoOfNatIso reindexNatIso
  let eReindex := Functor.Final.colimitIso reindex targetDiagram
  let E : Scheme.genericPointResidueSpectrum X' ≅ Scheme.genericPointResidueSpectrum X := by
    change (∐ sourceFamily) ≅ (∐ targetFamily)
    exact eComponents ≪≫ eReindexCoproduct ≪≫ eReindex
  have residueIso_fromSpec (ξ : genericPoints X') :
      Spec.map (residueIso ξ).hom ≫ X.fromSpecResidueField (reindexPointVal ξ).1 =
      Spec.map (α.residueFieldMap ξ.1) ≫ X.fromSpecResidueField (α ξ.1) := by
    dsimp [residueIso]
    rw [Spec.map_comp, Category.assoc,
      Scheme.residueFieldCongr_fromSpecResidueField (pointMap_reindex ξ).symm]
  have hcomm : E.hom ≫ Scheme.fromGenericPointResidueFields X =
      Scheme.fromGenericPointResidueFields X' ≫ α := by
    let cover : (∐ sourceFamily).OpenCover :=
      Scheme.Cover.copy
        (Scheme.IsLocallyDirected.openCover (Discrete.functor sourceFamily))
        (genericPoints X') sourceFamily (Limits.Sigma.ι sourceFamily)
        discreteEquiv.symm (fun _ => Iso.refl _) (by intro ξ; rfl)
    apply Scheme.Cover.hom_ext cover
    intro ξ
    dsimp only [cover] at ξ
    change genericPoints X' at ξ
    change Limits.Sigma.ι sourceFamily ξ ≫ E.hom ≫
        Scheme.fromGenericPointResidueFields X =
      Limits.Sigma.ι sourceFamily ξ ≫ Scheme.fromGenericPointResidueFields X' ≫ α
    dsimp [E, eComponents, Scheme.genericPointResidueSpectrum,
      Scheme.fromGenericPointResidueFields]
    simp only [Category.assoc]
    rw [Limits.Sigma.ι_mapIso_hom_assoc componentIso ξ
      (eReindexCoproduct.hom ≫ eReindex.hom ≫
        Limits.Sigma.desc (fun η : genericPoints X => X.fromSpecResidueField η.1))]
    rw [Limits.HasColimit.ι_isoOfNatIso_hom_assoc reindexNatIso (Discrete.mk ξ)
      (eReindex.hom ≫
        Limits.Sigma.desc (fun η : genericPoints X => X.fromSpecResidueField η.1))]
    rw [Functor.Final.ι_colimitIso_hom_assoc reindex targetDiagram (Discrete.mk ξ)
      (Limits.Sigma.desc (fun η : genericPoints X => X.fromSpecResidueField η.1))]
    have hreindex : reindexNatIso.hom.app (Discrete.mk ξ) = 𝟙 _ := by
      dsimp [reindexNatIso]
      rfl
    rw [hreindex, Category.id_comp, Limits.Sigma.ι_comp_desc_assoc]
    simp only [componentIso, Functor.mapIso_hom, Scheme.Spec_map, Iso.op_hom, Opposite.unop_op]
    dsimp [targetDiagram]
    rw [Limits.Sigma.ι_comp_desc, residueIso_fromSpec]
    exact Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField α ξ.1
  exact ⟨E, hcomm⟩

/-- The closed immersion of the reduction of a scheme is a homeomorphism. -/
private theorem exists_homeomorph_nilradical_subschemeι (X : Scheme.{u}) :
    ∃ e : X.nilradical.subscheme ≃ₜ X, ∀ x, X.nilradical.subschemeι x = e x :=
  have hsurj : Function.Surjective X.nilradical.subschemeι := fun x ↦
    Set.mem_range.mp (by rw [X.nilradical.range_subschemeι, Scheme.support_nilradical]; trivial)
  ⟨X.nilradical.subschemeι.isClosedEmbedding.isEmbedding.toHomeomorphOfSurjective hsurj,
    fun _ ↦ rfl⟩

namespace Scheme

/-- **Stacks Project, Tag 035O.** The normalization of `X` is canonically the normalization of
the reduction of `X`: there is an isomorphism of normalizations over `X`. -/
@[stacks 0BXR "normalization of reduction"]
theorem exists_normalizationScheme_iso_reduction (X : Scheme.{u})
    (hX : ∀ U : X.Opens, IsCompact (U : Set X) → (irreducibleComponents U).Finite) :
    ∃ e : X.normalizationScheme hX ≅
        X.nilradical.subscheme.normalizationScheme (X.finite_irreducibleComponents_reduction hX),
      e.hom ≫ X.nilradical.subscheme.normalization
          (X.finite_irreducibleComponents_reduction hX) ≫ X.nilradical.subschemeι =
        X.normalization hX := by
  classical
  let I := X.nilradical
  let α := I.subschemeι
  obtain ⟨eX, heX⟩ := exists_homeomorph_nilradical_subschemeι X
  have hres (x : I.subscheme) : IsIso (α.residueFieldMap x) :=
    isIso_residueFieldMap_of_stalkMap_surjective α x (α.stalkMap_surjective x)
  obtain ⟨E, hE⟩ := exists_genericPointResidueSpectrum_iso α eX heX hres
  let hred := X.finite_irreducibleComponents_reduction hX
  let f := Scheme.fromGenericPointResidueFields X
  let f' := Scheme.fromGenericPointResidueFields I.subscheme
  have : QuasiCompact f := Scheme.quasiCompactFromGenericPointResidueFields X hX
  have : QuasiSeparated f := Scheme.quasiSeparatedFromGenericPointResidueFields X
  have : QuasiCompact f' :=
    Scheme.quasiCompactFromGenericPointResidueFields I.subscheme hred
  have : QuasiSeparated f' := Scheme.quasiSeparatedFromGenericPointResidueFields I.subscheme
  let g₀ : Scheme.genericPointResidueSpectrum X ⟶ I.subscheme := E.inv ≫ f'
  have hfactor : f = g₀ ≫ α := by
    calc
      f = E.inv ≫ (E.hom ≫ f) := by simp
      _ = E.inv ≫ (f' ≫ α) := by rw [hE]
      _ = g₀ ≫ α := by simp [g₀, Category.assoc]
  let g := f.normalizationDesc g₀ α hfactor
  have hgComp : g ≫ α = f.fromNormalization := f.normalizationDesc_comp g₀ α hfactor
  have hi : E.hom ≫ f.toNormalization ≫ g = f' := by
    rw [f.toNormalization_normalizationDesc g₀ α hfactor]
    dsimp [g₀]
    simp
  have hUP : ∀ (T : Scheme.{u}) (j : Scheme.genericPointResidueSpectrum I.subscheme ⟶ T)
      (q : T ⟶ I.subscheme), IsIntegralHom q → j ≫ q = f' →
        ∃! k : X.normalizationScheme hX ⟶ T,
          (E.hom ≫ f.toNormalization) ≫ k = j ∧ k ≫ q = g := by
    intro T j q hq hj
    let j₀ : Scheme.genericPointResidueSpectrum X ⟶ T := E.inv ≫ j
    have hj₀ : j₀ ≫ q = g₀ := by
      dsimp [j₀, g₀]
      rw [Category.assoc, hj]
    obtain ⟨k, hk, hku⟩ :=
      Scheme.Hom.normalizationDesc_universalProperty f g₀ α hfactor T j₀ q hq hj₀
    refine ⟨k, ⟨?_, hk.2⟩, ?_⟩
    · dsimp [j₀] at hk
      calc
        (E.hom ≫ f.toNormalization) ≫ k = E.hom ≫ j₀ := by
          calc
            (E.hom ≫ f.toNormalization) ≫ k =
                E.hom ≫ (f.toNormalization ≫ k) := by simp [Category.assoc]
            _ = E.hom ≫ j₀ := congrArg (fun t => E.hom ≫ t) hk.1
        _ = j := by simpa only [j₀] using Iso.hom_inv_id_assoc E j
    · intro k' hk'
      apply hku k'
      constructor
      · calc
          f.toNormalization ≫ k' = E.inv ≫ ((E.hom ≫ f.toNormalization) ≫ k') := by
            simp [Category.assoc]
          _ = E.inv ≫ j := congrArg (fun t => E.inv ≫ t) hk'.1
          _ = j₀ := rfl
      · exact hk'.2
  obtain ⟨e, he, -⟩ :=
    (Scheme.Hom.normalization_universalProperty_iff_existsUnique_iso f'
      (E.hom ≫ f.toNormalization) g hi).1 hUP
  refine ⟨e, ?_⟩
  change (e.hom ≫ f'.fromNormalization) ≫ α = f.fromNormalization
  rw [he.2]
  exact hgComp

end Scheme

end AlgebraicGeometry

end
