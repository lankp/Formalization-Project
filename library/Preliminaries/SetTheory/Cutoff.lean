/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Size/Cutoff.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; corrected; reduced to the
declarations that this library needs; names of modules. It was changed by Pat Lank in 2026.
-/
module

public import Preliminaries.SetTheory.Cardinal.SizeBound
public import Preliminaries.SetTheory.Monomorphism
public import Preliminaries.SetTheory.Pullback
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Preliminaries.SetTheory.Affine

/-!
# Constructions with schemes of bounded size

For a cardinal `κ` write `Sch_κ` for the category of schemes of size below `κ`. It is closed under
the constructions of [Stacks, Tag 000R], for `κ` an uncountable strong limit cardinal, and of
uncountable cofinality for (2).

## Main results

* `AlgebraicGeometry.Scheme.size_pullback_lt`: fibre products.
* `AlgebraicGeometry.Scheme.size_sigmaObj_lt`: countable coproducts.
* `AlgebraicGeometry.Scheme.size_lt_of_isOpenImmersion`,
  `AlgebraicGeometry.Scheme.size_lt_of_isClosedImmersion`: open and closed subschemes.
* `AlgebraicGeometry.Scheme.size_lt_of_locallyOfFiniteType_of_quasiCompact`: schemes of finite type.
* `AlgebraicGeometry.Scheme.size_lt_of_openCover`: schemes with a small open covering.
* `AlgebraicGeometry.Scheme.size_lt_of_locallyOfFiniteType_of_affineCover`: schemes locally of
  finite type with a small affine covering.
* `AlgebraicGeometry.Scheme.size_lt_of_mono_quasiCompact`,
  `AlgebraicGeometry.Scheme.size_lt_of_mono_locallyOfFinitePresentation`: sources of monomorphisms.
* `AlgebraicGeometry.Scheme.size_Spec`: the size of `Spec R`, with the bounds for finite type
  algebras, localizations and subrings after it.

## References

* [Stacks Project, Tag 000J](https://stacks.math.columbia.edu/tag/000J)
* [Stacks Project, Tag 000R](https://stacks.math.columbia.edu/tag/000R)
-/

@[expose] public section

open Cardinal CategoryTheory CategoryTheory.Limits Ordinal

universe u

namespace AlgebraicGeometry

variable {κ : Cardinal.{u}}

/-! ### (1) Fibre products -/

/-- The fibre product of two objects of `Sch_κ` over any scheme is an object of `Sch_κ`. -/
@[stacks 000R "(1)"]
theorem Scheme.size_pullback_lt {X Y S : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S)
    (hX : X.size < κ) (hY : Y.size < κ) : (pullback f g).size < κ :=
  (Scheme.size_pullback_le f g).trans_lt (max_lt hX hY)

/-! ### (2) Countable coproducts -/

/-- Let `κ` be uncountable of uncountable cofinality. A countable coproduct of objects of `Sch_κ`
is an object of `Sch_κ`. -/
@[stacks 000R "(2)"]
theorem Scheme.size_sigmaObj_lt (hκ : ℵ₀ < κ) (hcof : ℵ₀ < κ.ord.cof) {ι : Type u}
    (hι : #ι ≤ ℵ₀) (Y : ι → Scheme.{u}) (hY : ∀ i, (Y i).size < κ) : (∐ Y).size < κ :=
  (schemeSize_coproduct_le Y (max ℵ₀ (⨆ i, (Y i).size)) (le_max_left _ _)
    (hι.trans (le_max_left _ _)) fun j ↦
      (le_ciSup Cardinal.bddAbove_of_small j).trans (le_max_right _ _)).trans_lt
    (max_lt hκ (iSup_lt_of_lt_cof_ord (hι.trans_lt hcof) hY))

/-! ### (8) Monomorphisms, and the immersions (3), (4) -/

/-- The source of a quasi-compact monomorphism into an object of `Sch_κ` is an object of
`Sch_κ`. -/
@[stacks 000R "(8)"]
theorem Scheme.size_lt_of_mono_quasiCompact {X Y : Scheme.{u}} (f : X ⟶ Y) [Mono f]
    [QuasiCompact f] (hY : Y.size < κ) : X.size < κ :=
  (Scheme.size_le_of_mono_quasiCompact f).trans_lt hY

/-- The source of a monomorphism locally of finite presentation into an object of `Sch_κ` is an
object of `Sch_κ`. -/
@[stacks 000R "(8)"]
theorem Scheme.size_lt_of_mono_locallyOfFinitePresentation {X Y : Scheme.{u}} (f : X ⟶ Y)
    [Mono f] [LocallyOfFinitePresentation f] (hY : Y.size < κ) : X.size < κ :=
  (Scheme.size_le_of_mono_locallyOfFinitePresentation f).trans_lt hY

/-- The source of an open immersion into an object of `Sch_κ` is an object of `Sch_κ`. -/
@[stacks 000R "(3)"]
theorem Scheme.size_lt_of_isOpenImmersion {U S : Scheme.{u}} (f : U ⟶ S)
    [IsOpenImmersion f] (hS : S.size < κ) : U.size < κ :=
  Scheme.size_lt_of_mono_locallyOfFinitePresentation f hS

/-- The source of a closed immersion into an object of `Sch_κ` is an object of `Sch_κ`. -/
@[stacks 000R "(4)"]
theorem Scheme.size_lt_of_isClosedImmersion {T S : Scheme.{u}} (f : T ⟶ S)
    [IsClosedImmersion f] (hS : S.size < κ) : T.size < κ :=
  Scheme.size_lt_of_mono_quasiCompact f hS

/-! ### (6) Small open coverings -/

/-- Let `S` have an open covering whose index set and members have size at most `size(T) ^ ℵ₀`,
for some object `T` of `Sch_κ`. Then `S` is an object of `Sch_κ`. -/
@[stacks 000R "(6)"]
theorem Scheme.size_lt_of_openCover (hκ : ℵ₀ < κ) (hsl : Cardinal.IsStrongPrelimit κ)
    {S : Scheme.{u}} {I : Type u} [Nonempty I] (U : I → S.Opens) (hcov : ⨆ i, U i = ⊤)
    {T : Scheme.{u}} (hT : T.size < κ) (hI : #I ≤ T.size ^ ℵ₀)
    (hU : ∀ i, (↑(U i) : Scheme.{u}).size ≤ T.size ^ ℵ₀) : S.size < κ :=
  ((Scheme.size_le_of_iSup_eq_top U hcov).trans (max_le hI (ciSup_le' hU))).trans_lt
    (power_aleph0_lt_of_isStrongPrelimit hκ hsl hT)

/-! ### (5) Finite type morphisms -/

/-- A scheme of finite type over `S` has size at most that of `S`. -/
theorem Scheme.size_le_of_locallyOfFiniteType_of_quasiCompact {X S : Scheme.{u}} (f : X ⟶ S)
    [LocallyOfFiniteType f] [QuasiCompact f] : X.size ≤ S.size := by
  have : Nonempty S.affineOpens := ⟨⟨⊥, isAffineOpen_bot S⟩⟩
  have hcov : ⨆ V : S.affineOpens, f ⁻¹ᵁ V.1 = ⊤ :=
    f.iSup_preimage_eq_top (iSup_affineOpens_eq_top S)
  refine (Scheme.size_le_of_iSup_eq_top (fun V : S.affineOpens ↦ f ⁻¹ᵁ V.1) hcov).trans
    (max_le (Scheme.mk_affineOpens_le_size S) (ciSup_le' fun V ↦ ?_))
  have : IsAffine (↑V.1 : Scheme.{u}) := V.2
  have : CompactSpace (↑(f ⁻¹ᵁ V.1) : Scheme.{u}) :=
    QuasiCompact.compactSpace_of_compactSpace (f ∣_ V.1)
  exact (Scheme.size_le_of_locallyOfFiniteType (f ∣_ V.1)).trans (Scheme.size_coe_opens_le S V.1)

/-- A scheme of finite type over an object of `Sch_κ` is an object of `Sch_κ`. -/
@[stacks 000R "(5)"]
theorem Scheme.size_lt_of_locallyOfFiniteType_of_quasiCompact {T S : Scheme.{u}} (f : T ⟶ S)
    [LocallyOfFiniteType f] [QuasiCompact f] (hS : S.size < κ) : T.size < κ :=
  (Scheme.size_le_of_locallyOfFiniteType_of_quasiCompact f).trans_lt hS

/-! ### (7) Morphisms locally of finite type with a small affine covering -/

/-- Let `T` be locally of finite type over an object `S` of `Sch_κ`, with an affine open covering
by at most `size(S) ^ ℵ₀` members. Then `T` is an object of `Sch_κ`. -/
@[stacks 000R "(7)"]
theorem Scheme.size_lt_of_locallyOfFiniteType_of_affineCover (hκ : ℵ₀ < κ)
    (hsl : Cardinal.IsStrongPrelimit κ) {T S : Scheme.{u}} (f : T ⟶ S)
    [LocallyOfFiniteType f] {I : Type u} [Nonempty I] (V : I → T.affineOpens)
    (hcov : ⨆ i, (V i).1 = ⊤) (hI : #I ≤ S.size ^ ℵ₀) (hS : S.size < κ) : T.size < κ := by
  refine Scheme.size_lt_of_openCover hκ hsl (fun i ↦ (V i).1) hcov hS hI fun i ↦ ?_
  have : IsAffine (↑(V i).1 : Scheme.{u}) := (V i).2
  exact (Scheme.size_le_of_locallyOfFiniteType ((V i).1.ι ≫ f)).trans
    (self_le_power _ one_le_aleph0)

/-! ### (9) Affine schemes and cardinality of rings -/

/-- An affine scheme whose ring of global sections has cardinality at most `size(T) ^ ℵ₀`, for
some object `T` of `Sch_κ`, is an object of `Sch_κ`. -/
@[stacks 000R "(9)"]
theorem Scheme.size_lt_of_isAffine_of_mk_le (hκ : ℵ₀ < κ)
    (hsl : Cardinal.IsStrongPrelimit κ) {S T : Scheme.{u}} [IsAffine S] (hT : T.size < κ)
    (h : Cardinal.mk Γ(S, ⊤) ≤ T.size ^ ℵ₀) : S.size < κ :=
  (Scheme.size_of_isAffine S).trans_lt
    (max_lt hκ (h.trans_lt (power_aleph0_lt_of_isStrongPrelimit hκ hsl hT)))

/-- The ring of global sections of `Spec R` has the cardinality of `R`. -/
private theorem mk_Γ_Spec (R : CommRingCat.{u}) : Cardinal.mk Γ(Spec R, ⊤) = Cardinal.mk R :=
  mk_congr (Scheme.ΓSpecIso R).commRingCatIsoToRingEquiv.toEquiv

/-- If `#R ≤ size(T) ^ ℵ₀` for some object `T` of `Sch_κ`, then `Spec R` is an object of `Sch_κ`. -/
@[stacks 000R "(9)"]
theorem Scheme.size_Spec_lt_of_mk_le (hκ : ℵ₀ < κ) (hsl : Cardinal.IsStrongPrelimit κ)
    (R : CommRingCat.{u}) {T : Scheme.{u}} (hT : T.size < κ)
    (h : Cardinal.mk R ≤ T.size ^ ℵ₀) : (Spec R).size < κ :=
  Scheme.size_lt_of_isAffine_of_mk_le hκ hsl hT
    (mk_Γ_Spec R ▸ h)

/-- The size of `Spec R` is `max ℵ₀ #R`. -/
theorem Scheme.size_Spec (R : CommRingCat.{u}) :
    (Spec R).size = max ℵ₀ (Cardinal.mk R) := by
  rw [Scheme.size_of_isAffine, mk_Γ_Spec]

/-- If `Spec R` is an object of `Sch_κ` and `#A ≤ max ℵ₀ #R`, then `Spec A` is an object of
`Sch_κ`. -/
theorem Scheme.size_Spec_lt_of_mk_le_max (hκ : ℵ₀ < κ) (hsl : Cardinal.IsStrongPrelimit κ)
    {R A : Type u} [CommRing R] [CommRing A]
    (hR : (Spec (CommRingCat.of R)).size < κ)
    (h : Cardinal.mk A ≤ max ℵ₀ (Cardinal.mk R)) : (Spec (CommRingCat.of A)).size < κ :=
  Scheme.size_Spec_lt_of_mk_le hκ hsl _ hR
    (h.trans ((Scheme.size_Spec _).symm.trans_le (self_le_power _ one_le_aleph0)))

/-- If `Spec R` is an object of `Sch_κ` and `A` is an `R`-algebra of finite type, then `Spec A` is
an object of `Sch_κ`. -/
@[stacks 000R "(9)(b)"]
theorem Scheme.size_Spec_lt_of_finiteType (hκ : ℵ₀ < κ)
    (hsl : Cardinal.IsStrongPrelimit κ) (R A : Type u) [CommRing R] [CommRing A]
    [Algebra R A] [Algebra.FiniteType R A] (hR : (Spec (CommRingCat.of R)).size < κ) :
    (Spec (CommRingCat.of A)).size < κ :=
  Scheme.size_Spec_lt_of_mk_le_max hκ hsl hR (mk_le_of_algebra_finiteType R A)

/-- If `Spec R` is an object of `Sch_κ` and `A` is a localization of `R`, then `Spec A` is an
object of `Sch_κ`. -/
@[stacks 000R "(9)(c)"]
theorem Scheme.size_Spec_lt_of_isLocalization (hκ : ℵ₀ < κ)
    (hsl : Cardinal.IsStrongPrelimit κ) {R : Type u} [CommRing R] (M : Submonoid R)
    (A : Type u) [CommRing A] [Algebra R A] [IsLocalization M A]
    (hR : (Spec (CommRingCat.of R)).size < κ) : (Spec (CommRingCat.of A)).size < κ :=
  Scheme.size_Spec_lt_of_mk_le_max hκ hsl hR (mk_le_of_isLocalization M A)

/-- If `Spec R` is an object of `Sch_κ` and `R'` is a subring of `R`, then `Spec R'` is an object
of `Sch_κ`. -/
@[stacks 000R "(9)(e)"]
theorem Scheme.size_Spec_lt_of_subring (hκ : ℵ₀ < κ) (hsl : Cardinal.IsStrongPrelimit κ)
    {R : Type u} [CommRing R] (R' : Subring R)
    (hR : (Spec (CommRingCat.of R)).size < κ) : (Spec (CommRingCat.of R')).size < κ :=
  Scheme.size_Spec_lt_of_mk_le_max hκ hsl hR
    ((mk_le_of_injective Subtype.val_injective).trans (le_max_right _ _))

end AlgebraicGeometry
