/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Variety/Curve/SectionDegree.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.Artinian.Basic
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.InvertibleTrivialization
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Divisors.DivisorSum.Basic
public import SchemeTheory.Divisors.EffectiveCartier.Decomposition
public import SchemeTheory.Divisors.EffectiveCartierComplement
public import SchemeTheory.Divisors.RegularSectionCorrespondence
public import SchemeTheory.Divisors.RegularSectionIntegral
public import SchemeTheory.Divisors.ZeroSchemeCanonicalSection
public import SchemeTheory.MorphismsOfSchemes.FiniteType.NoetherianSource
public import SchemeTheory.PicardSchemesOfCurves.GaloisDescent.Pullback
public import SchemeTheory.PropertiesOfSchemes.RegularCharacterization
public import SchemeTheory.Schemes.FactorizationCriterion
public import SchemeTheory.Varieties.ComponentMultiplicity.ZeroDimensional
public import SchemeTheory.Varieties.Curve.DivisorDegree
public import SchemeTheory.Varieties.CurveDegreeTensor.Cohomological
public import SchemeTheory.Varieties.CurveDegreeZeroScheme.Basic
public import SchemeTheory.Varieties.CurveLocalRing.EffectiveCartier
public import SchemeTheory.Varieties.PicardBaseChange.MulIsomorphism

/-!
# Invertible modules with a nonzero section on a proper curve

Let `X` be an integral scheme proper of dimension at most one over a field `k`, and let `ℒ` be an
invertible `𝒪_X`-module with a nonzero global section `s`. The zero scheme `Z(s)` is an effective
Cartier divisor finite over `k`, and

`deg(ℒ) = dim_k H⁰(Z(s), ℒ|_{Z(s)})`.

Hence the degree is positive if `s` vanishes at some point, and multiplication by `s` is an
isomorphism `𝒪_X ≅ ℒ` if the degree is at most zero.

## Main results

* `AlgebraicGeometry.isFinite_zeroScheme_of_eval_top_ne_zero`: the zero scheme of `s` is finite
  over `k`.
* `AlgebraicGeometry.nonvanishingLocus_eq_compl_supportSet_zeroScheme`: the nonvanishing locus of
  `s` is the complement of its zero scheme.
* `AlgebraicGeometry.isZero_cohomologyOverField_pos_of_isAffine`: the cohomology of a
  quasi-coherent module on an affine scheme vanishes in positive degrees.
* `AlgebraicGeometry.eulerCharacteristic_eq_finrank_cohomologyOverField_zero_of_isFinite`: on a
  scheme finite over `k` the Euler characteristic of a coherent module is the dimension of `H⁰`.
* `AlgebraicGeometry.forall_finiteDimensional_cohomologyOverField_unit`: the cohomology of the
  structure sheaf of a proper scheme is finite-dimensional.
* `AlgebraicGeometry.invertibleCurveDegree_eq_finrank_cohomologyOverField_zero_zeroScheme`: the
  degree of `ℒ` as the dimension of `H⁰(Z(s), ℒ|_{Z(s)})`; for a regular section on a scheme that
  need not be integral, the same with the suffix `_of_isRegularSection`.
* `AlgebraicGeometry.nonempty_pullback_zeroScheme_iso_unit`: the restriction of `ℒ` to `Z(s)` is
  trivial; for a regular section, the same with the suffix `_of_isRegularSection`.
* `AlgebraicGeometry.invertibleCurveDegree_pos_of_eval_top_ne_zero`: the degree is positive if `s`
  vanishes at some point.
* `AlgebraicGeometry.isIso_unitHomEquiv_symm_of_invertibleCurveDegree_nonpos`: if the degree is at
  most zero, multiplication by `s` is an isomorphism.
* `AlgebraicGeometry.isTrivial_of_invertibleCurveDegree_nonpos`: if the degree is at most zero,
  `ℒ` is trivial.
* `AlgebraicGeometry.nonempty_nonvanishingLocus_of_eval_top_ne_zero`: the nonvanishing locus of a
  nonzero section is nonempty.
* `AlgebraicGeometry.invertibleCurveDegree_tensorSheaf_tensorPowerModule_neg_one`: the degree of
  `ℒ ⊗ 𝒩^{⊗ -1}` is `deg(ℒ) - deg(𝒩)`.

## References

* [Stacks Project, Tag 0B40](https://stacks.math.columbia.edu/tag/0B40)
* [Stacks Project, Tag 0AYY](https://stacks.math.columbia.edu/tag/0AYY)
* [Stacks Project, Tag 01X0](https://stacks.math.columbia.edu/tag/01X0)
* [Stacks Project, Tag 01XB](https://stacks.math.columbia.edu/tag/01XB)
* [Stacks Project, Tag 02O6](https://stacks.math.columbia.edu/tag/02O6)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open DCAG.SheafOfModules.TensorStalkRingedSpace (toTensorSheafSection)
open DCAG.SheafOfModules (tensorPairing nonvanishingLocus nonvanishingOpen)
open DCAG.SheafOfModules.Invertible (tensorPowerModule mulNegOneIso)
open DCAG.AlgebraicGeometry.ComponentDegrees
  (discreteTopology_of_isProper_of_topologicalKrullDim_le_zero)

universe u

-- Sheafification on the opens of a space is the instance of the small site here; the instance for
-- enlarged coefficients would make the abelian structures built from it differ by unfolding.
attribute [-instance] TopCat.hasSheafify_addCommGrpCat_max

/-- The tensor product of two sheaves of modules on the scheme `X`. -/
local macro:70 E:term:70 " ⊗ₘ[" X:term "] " F:term:71 : term =>
  `(((DCAG.SheafOfModules.Tensor.sheafTensor
    ⟨(AlgebraicGeometry.Scheme.toLocallyRingedSpace $X).toRingedSpace.presheaf,
      (AlgebraicGeometry.Scheme.toLocallyRingedSpace $X).toRingedSpace.IsSheaf⟩).obj $E).obj $F)

namespace AlgebraicGeometry

variable (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

/-! ### The zero scheme of a nonzero section -/

/-- The zero scheme of a nonzero global section on an integral scheme is an effective Cartier
divisor. -/
private theorem isEffectiveCartierDivisor_zeroScheme_of_eval_top_ne_zero [IsIntegral X]
    (L : X.Modules) [DCAG.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L]
    (s : L.sections) (hs : s.eval (op ⊤) ≠ 0) :
    DCAG.Divisors.IsEffectiveCartierDivisor (zeroScheme X L (s.eval (op ⊤))) :=
  (isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection X L s).mpr
    (isRegularSection_of_eval_top_ne_zero L s hs)

/-- Let `X` be an integral scheme proper of dimension at most one over a field. The zero scheme of a
nonzero global section of an invertible module on `X` is finite over the field. -/
theorem isFinite_zeroScheme_of_eval_top_ne_zero [IsProper f] [IsIntegral X]
    (hdim : topologicalKrullDim X ≤ 1) (L : X.Modules)
    [DCAG.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L] (s : L.sections)
    (hs : s.eval (op ⊤) ≠ 0) :
    IsFinite ((zeroScheme X L (s.eval (op ⊤))).subschemeι ≫ f) :=
  have _hD := isEffectiveCartierDivisor_zeroScheme_of_eval_top_ne_zero L s hs
  isFinite_divisorSubscheme k f hdim (zeroScheme X L (s.eval (op ⊤)))

/-- On an integral scheme the nonvanishing locus of a nonzero global section of an invertible module
is the complement of its zero scheme. -/
theorem nonvanishingLocus_eq_compl_supportSet_zeroScheme [IsIntegral X] (L : X.Modules)
    [DCAG.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L] (s : L.sections)
    (hs : s.eval (op ⊤) ≠ 0) :
    nonvanishingLocus (X := X.toRingedSpace) L s =
      (zeroScheme X L (s.eval (op ⊤))).supportSetᶜ :=
  have hreg : IsRegularSection X.sheaf.obj X.ringCatSheaf.property s :=
    isRegularSection_of_eval_top_ne_zero L s hs
  have _hD := isEffectiveCartierDivisor_zeroScheme_of_eval_top_ne_zero L s hs
  have hsec : _root_.SheafOfModules.sectionsMap
      (invertibleSheafIsoZeroSchemeOfIsRegularSection L s hreg).hom s =
      DCAG.Divisors.canonicalSections (zeroScheme X L (s.eval (op ⊤))) :=
    Scheme.Modules.sections_ext_of_eval_top
      (invertibleSheafIsoZeroSchemeOfIsRegularSection_section L s hreg)
  (DCAG.SheafOfModules.nonvanishingLocus_sectionsMap X.toRingedSpace
    (invertibleSheafIsoZeroSchemeOfIsRegularSection L s hreg) s).symm.trans
      ((congrArg (nonvanishingLocus (X := X.toRingedSpace)
        (DCAG.Divisors.invertibleSheaf' (zeroScheme X L (s.eval (op ⊤))))) hsec).trans
          (DCAG.Divisors.nonvanishingChart_canonicalSections
            (zeroScheme X L (s.eval (op ⊤)))))

/-! ### The Euler characteristic on a scheme finite over the base field -/

/-- The cohomology of a quasi-coherent module on an affine scheme over a field vanishes in positive
degrees; see [Stacks, Tag 01XB]. -/
theorem isZero_cohomologyOverField_pos_of_isAffine {Z : Scheme.{u}} (g : Z ⟶ Spec (.of k))
    [IsAffine Z] (G : Z.Modules) [G.IsQuasicoherent] (i : ℕ) (hi : 0 < i) :
    IsZero (cohomologyOverField k g G i) :=
  (isZero_cohomologyOverField_iff_isZero_hgroup k g G i).mpr
    (DCAG.Cohomology.Cech.isZero_hgroup_of_isAffineOpen Z G ⊤ (isAffineOpen_top Z) i hi)

/-- On a scheme finite over a field `k` the Euler characteristic of a coherent module is the
dimension of its `H⁰` over `k`. -/
theorem eulerCharacteristic_eq_finrank_cohomologyOverField_zero_of_isFinite {Z : Scheme.{u}}
    (g : Z ⟶ Spec (.of k)) [IsFinite g] (G : Z.Modules) (hG : SheafOfModules.IsCoherent G) :
    @eulerCharacteristic k _ Z g _ G hG =
      (Module.finrank k (cohomologyOverField k g G 0) : ℤ) := by
  have hqc : G.IsQuasicoherent :=
    (DCAG.AlgebraicGeometry.CoherentTFAE.isQuasicoherent_isFiniteType_of_isCoherent G).1
  have hZ : IsAffine Z := isAffine_of_isAffineHom g
  have hz : ∀ m, 1 ≤ m → Module.finrank k (cohomologyOverField k g G m) = 0 := fun m hm ↦
    have := ModuleCat.subsingleton_of_isZero (isZero_cohomologyOverField_pos_of_isAffine k g G m hm)
    Module.finrank_zero_of_subsingleton
  rw [eulerCharacteristic_eq_finsum, finsum_eq_sum_of_support_subset
    (f := fun m : ℕ ↦ (-1 : ℤ) ^ m * (Module.finrank k (cohomologyOverField k g G m) : ℤ))
    (s := Finset.range 1) fun m hm ↦ ?_]
  · rw [Finset.sum_range_one]; ring
  · by_contra hn
    simp only [Finset.coe_range, Set.mem_Iio, not_lt] at hn
    simp [hz m hn] at hm

/-! ### The degree of an invertible module with a nonzero section -/

/-- The cohomology of the structure sheaf of a scheme proper over a field is finite-dimensional in
every degree; see [Stacks, Tag 02O6]. -/
theorem forall_finiteDimensional_cohomologyOverField_unit [IsProper f] (n : ℕ) :
    FiniteDimensional k (cohomologyOverField k f (SheafOfModules.unit X.ringCatSheaf) n) :=
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  finiteDimensional_cohomologyOverField_of_isProper k f (SheafOfModules.unit X.ringCatSheaf) n

/-- Let `ℒ` be an invertible module on a scheme proper of dimension at most one over a field `k`,
and let `s` be a regular global section of `ℒ`. Then `deg(ℒ) = dim_k H⁰(Z(s), ℒ|_{Z(s)})`, where
`Z(s)` is the zero scheme of `s`. -/
theorem invertibleCurveDegree_eq_finrank_cohomologyOverField_zero_zeroScheme_of_isRegularSection
    [IsProper f] (hdim : topologicalKrullDim X ≤ 1) (L : X.Modules)
    [hL : DCAG.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L] (s : L.sections)
    (hreg : IsRegularSection X.sheaf.obj X.ringCatSheaf.property s) :
    @invertibleCurveDegree k _ X f _ hdim L hL =
      (Module.finrank k (cohomologyOverField k
        ((zeroScheme X L (s.eval (op ⊤))).subschemeι ≫ f)
        ((Scheme.Modules.pullback (zeroScheme X L (s.eval (op ⊤))).subschemeι).obj L) 0) : ℤ) := by
  have hD : DCAG.Divisors.IsEffectiveCartierDivisor (zeroScheme X L (s.eval (op ⊤))) :=
    (isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection X L s).mpr hreg
  have hfin : IsFinite ((zeroScheme X L (s.eval (op ⊤))).subschemeι ≫ f) :=
    isFinite_divisorSubscheme k f hdim (zeroScheme X L (s.eval (op ⊤)))
  have hnoeth : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have hnoethZ : IsLocallyNoetherian (zeroScheme X L (s.eval (op ⊤))).subscheme :=
    isLocallyNoetherian_of_isFinite ((zeroScheme X L (s.eval (op ⊤))).subschemeι ≫ f)
  have hLstacks : DCAG.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L := hL
  have hLcoh : SheafOfModules.IsCoherent L :=
    DCAG.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isInvertible X L
  have hpull : SheafOfModules.IsCoherent
      ((Scheme.Modules.pullback (zeroScheme X L (s.eval (op ⊤))).subschemeι).obj L) :=
    isCoherent_pullback (zeroScheme X L (s.eval (op ⊤))).subschemeι L
  have hpush : SheafOfModules.IsCoherent
      ((Scheme.Modules.pushforward (zeroScheme X L (s.eval (op ⊤))).subschemeι).obj
        ((Scheme.Modules.pullback (zeroScheme X L (s.eval (op ⊤))).subschemeι).obj L)) :=
    isCoherent_pushforward_of_isClosedImmersion (zeroScheme X L (s.eval (op ⊤))).subschemeι _
  rw [invertibleCurveDegree_eq_eulerCharacteristic_zeroScheme_of_isRegularSection k f hdim L s hreg,
    eulerCharacteristic_pushforward_of_isClosedImmersion k
      (zeroScheme X L (s.eval (op ⊤))).subschemeι f
      ((Scheme.Modules.pullback (zeroScheme X L (s.eval (op ⊤))).subschemeι).obj L) hpull hpush,
    eulerCharacteristic_eq_finrank_cohomologyOverField_zero_of_isFinite k
      ((zeroScheme X L (s.eval (op ⊤))).subschemeι ≫ f)
      ((Scheme.Modules.pullback (zeroScheme X L (s.eval (op ⊤))).subschemeι).obj L) hpull]

/-- Let `ℒ` be an invertible module on an integral scheme proper of dimension at most one over a
field `k`, and let `s` be a nonzero global section of `ℒ`. Then `deg(ℒ) = dim_k H⁰(Z(s),
ℒ|_{Z(s)})`, where `Z(s)` is the zero scheme of `s`. -/
theorem invertibleCurveDegree_eq_finrank_cohomologyOverField_zero_zeroScheme [IsProper f]
    [IsIntegral X] (hdim : topologicalKrullDim X ≤ 1) (L : X.Modules)
    [hL : DCAG.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L] (s : L.sections)
    (hs : s.eval (op ⊤) ≠ 0) :
    @invertibleCurveDegree k _ X f _ hdim L hL =
      (Module.finrank k (cohomologyOverField k
        ((zeroScheme X L (s.eval (op ⊤))).subschemeι ≫ f)
        ((Scheme.Modules.pullback (zeroScheme X L (s.eval (op ⊤))).subschemeι).obj L) 0) : ℤ) :=
  invertibleCurveDegree_eq_finrank_cohomologyOverField_zero_zeroScheme_of_isRegularSection k f
    hdim L s (isRegularSection_of_eval_top_ne_zero L s hs)

/-- **The degree of an invertible module with a nonzero global section is nonnegative**, on a
proper integral scheme of dimension at most one over a field. -/
@[stacks 0B40 "part (1)"]
theorem invertibleCurveDegree_nonneg_of_eval_top_ne_zero [IsProper f] [IsIntegral X]
    (hdim : topologicalKrullDim X ≤ 1) (L : X.Modules)
    [hL : DCAG.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L] (s : L.sections)
    (hs : s.eval (op ⊤) ≠ 0) :
    0 ≤ @invertibleCurveDegree k _ X f _ hdim L hL := by
  rw [invertibleCurveDegree_eq_finrank_cohomologyOverField_zero_zeroScheme k f hdim L s hs]
  exact Int.natCast_nonneg _

/-! ### A section vanishing at a point -/

/-- If a nonzero global section of an invertible module on an integral scheme vanishes at some
point, its zero scheme is nonempty. -/
theorem nonempty_zeroScheme_subscheme_of_exists_notMem_nonvanishingLocus [IsIntegral X]
    (L : X.Modules) [DCAG.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L]
    (s : L.sections) (hs : s.eval (op ⊤) ≠ 0)
    (hzero : ∃ y : X, y ∉ nonvanishingLocus (X := X.toRingedSpace) L s) :
    Nonempty (zeroScheme X L (s.eval (op ⊤))).subscheme := by
  obtain ⟨y, hy⟩ := hzero
  rw [nonvanishingLocus_eq_compl_supportSet_zeroScheme L s hs] at hy
  simp only [Set.mem_compl_iff, not_not] at hy
  have : y ∈ Set.range (zeroScheme X L (s.eval (op ⊤))).subschemeι := by
    rw [Scheme.IdealSheafData.range_subschemeι]; exact hy
  obtain ⟨z, -⟩ := this
  exact ⟨z⟩

/-- The restriction of an invertible module to the zero scheme of a regular global section is
trivial, on a proper scheme of dimension at most one over a field. -/
theorem nonempty_pullback_zeroScheme_iso_unit_of_isRegularSection [IsProper f]
    (hdim : topologicalKrullDim X ≤ 1) (L : X.Modules)
    [hL : DCAG.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L] (s : L.sections)
    (hreg : IsRegularSection X.sheaf.obj X.ringCatSheaf.property s) :
    Nonempty ((Scheme.Modules.pullback (zeroScheme X L (s.eval (op ⊤))).subschemeι).obj L ≅
      SheafOfModules.unit (zeroScheme X L (s.eval (op ⊤))).subscheme.ringCatSheaf) := by
  have hD : DCAG.Divisors.IsEffectiveCartierDivisor (zeroScheme X L (s.eval (op ⊤))) :=
    (isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection X L s).mpr hreg
  have hfin : IsFinite ((zeroScheme X L (s.eval (op ⊤))).subschemeι ≫ f) :=
    isFinite_divisorSubscheme k f hdim (zeroScheme X L (s.eval (op ⊤)))
  have hdim0 : topologicalKrullDim (zeroScheme X L (s.eval (op ⊤))).subscheme ≤ 0 :=
    topologicalKrullDim_divisorSubscheme_le_zero hdim (zeroScheme X L (s.eval (op ⊤)))
  have hdisc : DiscreteTopology
      ((zeroScheme X L (s.eval (op ⊤))).subscheme : Type u) :=
    discreteTopology_of_isProper_of_topologicalKrullDim_le_zero k
      ((zeroScheme X L (s.eval (op ⊤))).subschemeι ≫ f) hdim0
  have hLpre : DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L := hL
  have hpull : DCAG.SheafOfModules.IsInvertible
      (zeroScheme X L (s.eval (op ⊤))).subscheme.presheaf
      (zeroScheme X L (s.eval (op ⊤))).subscheme.ringCatSheaf.2
      ((Scheme.Modules.pullback (zeroScheme X L (s.eval (op ⊤))).subschemeι).obj L) :=
    @DCAG.InvertiblePullback.isInvertible_pullback _ _
      (zeroScheme X L (s.eval (op ⊤))).subschemeι.toLRSHom.toShHom L hLpre
  exact DCAG.SheafOfModules.nonempty_iso_unit_of_discreteTopology
    (zeroScheme X L (s.eval (op ⊤))).subscheme _

/-- On an integral scheme proper of dimension at most one over a field, the restriction of an
invertible module to the zero scheme of a nonzero global section is trivial. -/
theorem nonempty_pullback_zeroScheme_iso_unit [IsProper f] [IsIntegral X]
    (hdim : topologicalKrullDim X ≤ 1) (L : X.Modules)
    [hL : DCAG.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L] (s : L.sections)
    (hs : s.eval (op ⊤) ≠ 0) :
    Nonempty ((Scheme.Modules.pullback (zeroScheme X L (s.eval (op ⊤))).subschemeι).obj L ≅
      SheafOfModules.unit (zeroScheme X L (s.eval (op ⊤))).subscheme.ringCatSheaf) :=
  nonempty_pullback_zeroScheme_iso_unit_of_isRegularSection k f hdim L s
    (isRegularSection_of_eval_top_ne_zero L s hs)

/-- On an integral scheme proper of dimension at most one over a field, an invertible module with a
nonzero global section whose zero scheme is nonempty has positive degree. -/
theorem invertibleCurveDegree_pos_of_nonempty_zeroScheme [IsProper f] [IsIntegral X]
    (hdim : topologicalKrullDim X ≤ 1) (L : X.Modules)
    [hL : DCAG.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L] (s : L.sections)
    (hs : s.eval (op ⊤) ≠ 0)
    (hne : Nonempty (zeroScheme X L (s.eval (op ⊤))).subscheme) :
    0 < @invertibleCurveDegree k _ X f _ hdim L hL := by
  obtain ⟨e⟩ := nonempty_pullback_zeroScheme_iso_unit k f hdim L s hs
  rw [invertibleCurveDegree_eq_finrank_cohomologyOverField_zero_zeroScheme k f hdim L s hs,
    finrank_cohomologyOverField_eq_of_iso k
      ((zeroScheme X L (s.eval (op ⊤))).subschemeι ≫ f) e 0]
  have _ : FiniteDimensional k (cohomologyOverField k
      ((zeroScheme X L (s.eval (op ⊤))).subschemeι ≫ f)
      (SheafOfModules.unit (zeroScheme X L (s.eval (op ⊤))).subscheme.ringCatSheaf) 0) :=
    forall_finiteDimensional_cohomologyOverField_unit k
      ((zeroScheme X L (s.eval (op ⊤))).subschemeι ≫ f) 0
  have _ : Nontrivial (cohomologyOverField k
      ((zeroScheme X L (s.eval (op ⊤))).subschemeι ≫ f)
      (SheafOfModules.unit (zeroScheme X L (s.eval (op ⊤))).subscheme.ringCatSheaf) 0) := by
    have _ : Nonempty ((⊤ : (zeroScheme X L (s.eval (op ⊤))).subscheme.Opens) :
        Type u) := ⟨⟨Classical.choice hne, trivial⟩⟩
    have _ : Nontrivial
        Γ(SheafOfModules.unit (zeroScheme X L (s.eval (op ⊤))).subscheme.ringCatSheaf, ⊤) :=
      Scheme.component_nontrivial (zeroScheme X L (s.eval (op ⊤))).subscheme ⊤
    exact (cohomologyOverFieldZeroEquivSections k
      ((zeroScheme X L (s.eval (op ⊤))).subschemeι ≫ f)
      (SheafOfModules.unit (zeroScheme X L (s.eval (op ⊤))).subscheme.ringCatSheaf)).nontrivial
  exact_mod_cast Module.finrank_pos (R := k)

/-- **[Stacks, Tag 0B40]**, part (2). On an integral scheme proper of dimension at most one over a
field, an invertible module with a nonzero global section that vanishes at some point has positive
degree. -/
@[stacks 0B40 "part (2)"]
theorem invertibleCurveDegree_pos_of_eval_top_ne_zero [IsProper f] [IsIntegral X]
    (hdim : topologicalKrullDim X ≤ 1) (L : X.Modules)
    [hL : DCAG.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L] (s : L.sections)
    (hs : s.eval (op ⊤) ≠ 0)
    (hzero : ∃ y : X, y ∉ nonvanishingLocus (X := X.toRingedSpace) L s) :
    0 < @invertibleCurveDegree k _ X f _ hdim L hL :=
  invertibleCurveDegree_pos_of_nonempty_zeroScheme k f hdim L s hs
    (nonempty_zeroScheme_subscheme_of_exists_notMem_nonvanishingLocus L s hs hzero)

/-! ### A section of an invertible module of nonpositive degree -/

/-- On an integral scheme proper of dimension at most one over a field, a nonzero global section of
an invertible module of degree at most zero has empty zero scheme. -/
theorem supportSet_zeroScheme_eq_empty_of_invertibleCurveDegree_nonpos [IsProper f] [IsIntegral X]
    (hdim : topologicalKrullDim X ≤ 1) (L : X.Modules)
    [hL : DCAG.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L] (s : L.sections)
    (hs : s.eval (op ⊤) ≠ 0) (hdeg : @invertibleCurveDegree k _ X f _ hdim L hL ≤ 0) :
    (zeroScheme X L (s.eval (op ⊤))).supportSet = ∅ := by
  by_contra hne
  obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hne
  have hrange : x ∈ Set.range (zeroScheme X L (s.eval (op ⊤))).subschemeι := by
    rw [Scheme.IdealSheafData.range_subschemeι]; exact hx
  obtain ⟨z, -⟩ := hrange
  exact absurd (invertibleCurveDegree_pos_of_nonempty_zeroScheme k f hdim L s hs ⟨z⟩)
    (not_lt.mpr hdeg)

/-- Multiplication by a nowhere vanishing global section of an invertible module is an isomorphism
`𝒪_X ⟶ ℒ`. -/
theorem isIso_unitHomEquiv_symm_of_nonvanishingLocus_eq_univ (L : X.Modules)
    [hL : DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.property L] (s : L.sections)
    (hs : nonvanishingLocus (X := X.toRingedSpace) L s = Set.univ) :
    IsIso (L.unitHomEquiv.symm s) := by
  have _ : ∀ x : X.toRingedSpace.carrier,
      IsLocalRing (DCAG.SheafOfModules.TensorStalkRingedSpace.ringStalk X.toRingedSpace x) :=
    fun x ↦ X.isLocalRing x
  have hLs : DCAG.SheafOfModules.IsInvertible X.toRingedSpace.presheaf
      (structureSheafRing X.toRingedSpace).property L := hL
  have hle : ∀ V : X.Opens, V ≤ nonvanishingOpen (X := X.toRingedSpace) L s := by
    intro V x _
    change x ∈ nonvanishingLocus (X := X.toRingedSpace) L s
    rw [hs]
    exact Set.mem_univ x
  exact DCAG.SheafOfModules.isIso_of_isIso_val_app _ fun A ↦ by
    rw [ConcreteCategory.isIso_iff_bijective]
    exact DCAG.SheafOfModules.bijective_smul_eval_of_le_nonvanishingOpen
      (X := X.toRingedSpace) L s A.unop (hle A.unop)

/-- A nonzero section of a module of nonpositive degree trivializes it. On a proper integral scheme
of dimension at most one over a field, let `ℒ` be an invertible module with `deg(ℒ) ≤ 0` and a
nonzero global section `s`. Then multiplication by `s` is an isomorphism `𝒪_X ⟶ ℒ`. See also
[Stacks, Tag 0B40]. -/
theorem isIso_unitHomEquiv_symm_of_invertibleCurveDegree_nonpos [IsProper f] [IsIntegral X]
    (hdim : topologicalKrullDim X ≤ 1) (L : X.Modules)
    [hL : DCAG.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L] (s : L.sections)
    (hs : s.eval (op ⊤) ≠ 0) (hdeg : @invertibleCurveDegree k _ X f _ hdim L hL ≤ 0) :
    IsIso (L.unitHomEquiv.symm s) :=
  have hL' : DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.property L := hL
  isIso_unitHomEquiv_symm_of_nonvanishingLocus_eq_univ L s
    (by
      rw [nonvanishingLocus_eq_compl_supportSet_zeroScheme L s hs,
        supportSet_zeroScheme_eq_empty_of_invertibleCurveDegree_nonpos k f hdim L s hs hdeg,
        Set.compl_empty])

/-- **[Stacks, Tag 0B40]**, part (4). On an integral scheme proper of dimension at most one over a
field, an invertible module of degree at most zero with a nonzero global section is isomorphic to
`𝒪_X`. -/
@[stacks 0B40 "part (4)"]
theorem isTrivial_of_invertibleCurveDegree_nonpos [IsProper f] [IsIntegral X]
    (hdim : topologicalKrullDim X ≤ 1) (L : X.Modules)
    [hL : DCAG.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L] (s : L.sections)
    (hs : s.eval (op ⊤) ≠ 0) (hdeg : @invertibleCurveDegree k _ X f _ hdim L hL ≤ 0) :
    DCAG.SheafOfModules.IsTrivial X.presheaf X.ringCatSheaf.property L :=
  have h := isIso_unitHomEquiv_symm_of_invertibleCurveDegree_nonpos k f hdim L s hs hdeg
  ⟨(@asIso _ _ _ _ (L.unitHomEquiv.symm s) h).symm⟩

/-! ### The nonvanishing locus of a nonzero section -/

/-- The inverse `𝒩^{⊗ -1}` of an invertible module is invertible. -/
private theorem isInvertible_tensorPowerModule_neg_one (N : X.Modules)
    [DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.property N] :
    DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.property
      (tensorPowerModule N (-1)) :=
  DCAG.SheafOfModules.TensorPower.isInvertible_tensorPower X.presheaf X.ringCatSheaf.property
    N (-1)

/-- The nonvanishing locus of a nonzero global section of an invertible module on an integral scheme
is nonempty. -/
theorem nonempty_nonvanishingLocus_of_eval_top_ne_zero [IsIntegral X] (L : X.Modules)
    [DCAG.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L] (s : L.sections)
    (hs : s.eval (op ⊤) ≠ 0) :
    (nonvanishingLocus (X := X.toRingedSpace) L s).Nonempty := by
  have hD := isEffectiveCartierDivisor_zeroScheme_of_eval_top_ne_zero L s hs
  rw [nonvanishingLocus_eq_compl_supportSet_zeroScheme L s hs, Set.nonempty_compl]
  intro hall
  have hnd := isNowhereDense_supportSet_of_isEffectiveCartierDivisor
    (zeroScheme X L (s.eval (op ⊤))) hD
  rw [IsNowhereDense, hall] at hnd
  simp only [closure_univ, interior_univ] at hnd
  obtain ⟨x⟩ : Nonempty X := inferInstance
  exact (Set.eq_empty_iff_forall_notMem.mp hnd x) (Set.mem_univ x)

/-! ### Twisting by the inverse of an invertible module -/

/-- For invertible modules `ℒ` and `𝒩` on a scheme, the module `ℒ ⊗ 𝒩^{⊗ -1}` is invertible. -/
theorem isInvertible_tensorSheaf_tensorPowerModule_neg_one (L N : X.Modules)
    [hL : DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.property L]
    [hN : DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.property N] :
    DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.property
      (L ⊗ₘ[X] (tensorPowerModule N (-1))) :=
  have hNinv := isInvertible_tensorPowerModule_neg_one N
  have _ : DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.property L := hL
  have _ : DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.property
      (tensorPowerModule N (-1)) := hNinv
  DCAG.SheafOfModules.tensorProduct_isInvertible X.presheaf X.ringCatSheaf.property L
    (tensorPowerModule N (-1))

/-- **The global section of `ℒ ⊗ 𝒩^{⊗ -1}` attached to a morphism `φ : 𝒩 ⟶ ℒ`**, for `𝒩`
invertible: tensor `φ` by `𝒩^{⊗ -1}` and read its source `𝒩 ⊗ 𝒩^{⊗ -1}` as `𝒪_X`. -/
noncomputable def tensorInverseHomSection (N L : X.Modules)
    [DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.property N] (φ : N ⟶ L) :
    (((DCAG.SheafOfModules.Tensor.sheafTensor
        ⟨X.toRingedSpace.presheaf, X.toRingedSpace.IsSheaf⟩).obj L).obj
        (tensorPowerModule N (-1))).sections :=
  (((DCAG.SheafOfModules.Tensor.sheafTensor
      ⟨X.toRingedSpace.presheaf, X.toRingedSpace.IsSheaf⟩).obj L).obj
      (tensorPowerModule N (-1))).unitHomEquiv
    ((mulNegOneIso X.presheaf X.ringCatSheaf.property N).inv ≫
      ((DCAG.SheafOfModules.Tensor.sheafTensor.{_, _, u, u, u}
          ⟨X.toRingedSpace.presheaf, X.toRingedSpace.IsSheaf⟩).flip.obj
        (tensorPowerModule N (-1))).map φ)

/-- **The section attached to a nonzero morphism is nonzero.** -/
theorem eval_top_tensorInverseHomSection_ne_zero (N L : X.Modules)
    [DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.property N] (φ : N ⟶ L)
    (hφ : φ ≠ 0) : (tensorInverseHomSection N L φ).eval (op ⊤) ≠ 0 := by
  have hinv := isInvertible_tensorPowerModule_neg_one N
  have hEq : ((DCAG.SheafOfModules.Tensor.sheafTensor.{_, _, u, u, u}
          ⟨X.toRingedSpace.presheaf, X.toRingedSpace.IsSheaf⟩).flip.obj
      (tensorPowerModule N (-1))).IsEquivalence := inferInstance
  have hAdd : ((DCAG.SheafOfModules.Tensor.sheafTensor.{_, _, u, u, u}
          ⟨X.toRingedSpace.presheaf, X.toRingedSpace.IsSheaf⟩).flip.obj
      (tensorPowerModule N (-1))).Additive := inferInstance
  intro h
  have hzero : (((DCAG.SheafOfModules.Tensor.sheafTensor
      ⟨X.toRingedSpace.presheaf, X.toRingedSpace.IsSheaf⟩).obj L).obj
      (tensorPowerModule N (-1))).unitHomEquiv
      0 = 0 :=
    Scheme.Modules.sections_ext_of_eval_top rfl
  have hs : tensorInverseHomSection N L φ =
      (((DCAG.SheafOfModules.Tensor.sheafTensor
          ⟨X.toRingedSpace.presheaf, X.toRingedSpace.IsSheaf⟩).obj L).obj
          (tensorPowerModule N (-1))).unitHomEquiv 0 := by
    rw [hzero]
    exact Scheme.Modules.sections_ext_of_eval_top h
  have hψ : (mulNegOneIso X.presheaf X.ringCatSheaf.property N).inv ≫
      ((DCAG.SheafOfModules.Tensor.sheafTensor.{_, _, u, u, u}
          ⟨X.toRingedSpace.presheaf, X.toRingedSpace.IsSheaf⟩).flip.obj
        (tensorPowerModule N (-1))).map φ =
      (0 : SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf
            ⟨X.toRingedSpace.presheaf, X.toRingedSpace.IsSheaf⟩) ⟶
          ((DCAG.SheafOfModules.Tensor.sheafTensor.{_, _, u, u, u}
              ⟨X.toRingedSpace.presheaf, X.toRingedSpace.IsSheaf⟩).flip.obj
            (tensorPowerModule N (-1))).obj L) :=
    (((DCAG.SheafOfModules.Tensor.sheafTensor
        ⟨X.toRingedSpace.presheaf, X.toRingedSpace.IsSheaf⟩).obj L).obj
        (tensorPowerModule N (-1))).unitHomEquiv.injective hs
  have hmap : ((DCAG.SheafOfModules.Tensor.sheafTensor.{_, _, u, u, u}
          ⟨X.toRingedSpace.presheaf, X.toRingedSpace.IsSheaf⟩).flip.obj
      (tensorPowerModule N (-1))).map φ = 0 :=
    ((Iso.inv_comp_eq (mulNegOneIso X.presheaf X.ringCatSheaf.property N)).mp hψ).trans
      Limits.comp_zero
  exact hφ (((DCAG.SheafOfModules.Tensor.sheafTensor.{_, _, u, u, u}
          ⟨X.toRingedSpace.presheaf, X.toRingedSpace.IsSheaf⟩).flip.obj
    (tensorPowerModule N (-1))).map_injective
      (hmap.trans (Functor.map_zero ((DCAG.SheafOfModules.Tensor.sheafTensor.{_, _, u, u, u}
          ⟨X.toRingedSpace.presheaf, X.toRingedSpace.IsSheaf⟩).flip.obj
        (tensorPowerModule N (-1))) N L).symm))

/-- **If multiplication by the section attached to `φ` is an isomorphism then so is `φ`.** -/
theorem isIso_of_isIso_unitHomEquiv_symm_tensorInverseHomSection (N L : X.Modules)
    [DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.property N] (φ : N ⟶ L)
    (h : IsIso ((((DCAG.SheafOfModules.Tensor.sheafTensor
        ⟨X.toRingedSpace.presheaf, X.toRingedSpace.IsSheaf⟩).obj L).obj
        (tensorPowerModule N (-1))).unitHomEquiv.symm
      (tensorInverseHomSection N L φ))) : IsIso φ := by
  have hinv := isInvertible_tensorPowerModule_neg_one N
  have hEq : ((DCAG.SheafOfModules.Tensor.sheafTensor.{_, _, u, u, u}
          ⟨X.toRingedSpace.presheaf, X.toRingedSpace.IsSheaf⟩).flip.obj
      (tensorPowerModule N (-1))).IsEquivalence := inferInstance
  rw [tensorInverseHomSection, Equiv.symm_apply_apply] at h
  let h' : IsIso ((mulNegOneIso X.presheaf X.ringCatSheaf.property N).inv ≫
      ((DCAG.SheafOfModules.Tensor.sheafTensor.{_, _, u, u, u}
          ⟨X.toRingedSpace.presheaf, X.toRingedSpace.IsSheaf⟩).flip.obj
        (tensorPowerModule N (-1))).map φ) := h
  let h2 : IsIso (((DCAG.SheafOfModules.Tensor.sheafTensor.{_, _, u, u, u}
          ⟨X.toRingedSpace.presheaf, X.toRingedSpace.IsSheaf⟩).flip.obj
      (tensorPowerModule N (-1))).map φ) :=
    @IsIso.of_isIso_comp_left _ _ _ _ _
      (mulNegOneIso X.presheaf X.ringCatSheaf.property N).inv
      (((DCAG.SheafOfModules.Tensor.sheafTensor.{_, _, u, u, u}
          ⟨X.toRingedSpace.presheaf, X.toRingedSpace.IsSheaf⟩).flip.obj
        (tensorPowerModule N (-1))).map φ)
      (Iso.isIso_inv (mulNegOneIso X.presheaf X.ringCatSheaf.property N)) h'
  exact isIso_of_fully_faithful ((DCAG.SheafOfModules.Tensor.sheafTensor.{_, _, u, u, u}
          ⟨X.toRingedSpace.presheaf, X.toRingedSpace.IsSheaf⟩).flip.obj
    (tensorPowerModule N (-1))) φ

/-- For invertible modules `ℒ` and `𝒩` on a proper curve over a field, the degree of `ℒ ⊗ 𝒩^{⊗ -1}`
is `deg(ℒ) - deg(𝒩)`. -/
theorem invertibleCurveDegree_tensorSheaf_tensorPowerModule_neg_one [IsCurve k f] [IsProper f]
    (hdim : topologicalKrullDim X ≤ 1) (N L : X.Modules)
    [hN : DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.property N]
    [hL : DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.property L] :
    @invertibleCurveDegree k _ X f _ hdim
        (L ⊗ₘ[X] (tensorPowerModule N (-1)))
        (isInvertible_tensorSheaf_tensorPowerModule_neg_one L N) =
      invertibleCurveDegree k f hdim L - invertibleCurveDegree k f hdim N := by
  have hNinv := isInvertible_tensorPowerModule_neg_one N
  have hTL : DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.property
      (L ⊗ₘ[X] (tensorPowerModule N (-1))) :=
    isInvertible_tensorSheaf_tensorPowerModule_neg_one L N
  have hTN : DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.property
      (N ⊗ₘ[X] (tensorPowerModule N (-1))) :=
    isInvertible_tensorSheaf_tensorPowerModule_neg_one N N
  have h1 := curveDegree_tensorSheaf_eq_add k f hdim L (tensorPowerModule N (-1)) 1 1
  have h2 := curveDegree_tensorSheaf_eq_add k f hdim N (tensorPowerModule N (-1)) 1 1
  have hN1 : SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u}
      (N ⊗ₘ[X] (tensorPowerModule N (-1))) 1 :=
    SheafOfModules.isFiniteLocallyFreeOfRank_tensorSheaf X N (tensorPowerModule N (-1)) 1 1
  have h3 : @curveDegree k _ X f _ hdim (N ⊗ₘ[X] (tensorPowerModule N (-1))) 1 hN1 = 0 :=
    (invertibleCurveDegree_eq_curveDegree_one k f hdim _).symm.trans
      (invertibleCurveDegree_eq_zero_of_iso_unit k f hdim _
        (mulNegOneIso X.presheaf X.ringCatSheaf.property N))
  refine (invertibleCurveDegree_eq_curveDegree_one k f hdim
    (L ⊗ₘ[X] (tensorPowerModule N (-1)))).trans ?_
  rw [invertibleCurveDegree_eq_curveDegree_one k f hdim L,
    invertibleCurveDegree_eq_curveDegree_one k f hdim N]
  simp only [one_mul, Nat.cast_one] at h1 h2 h3 ⊢
  lia

/-- **A nonzero morphism of invertible modules does not decrease the degree.** On a proper
curve over a field, a nonzero morphism `𝒩 ⟶ ℒ` of invertible modules forces
`deg(𝒩) ≤ deg(ℒ)`. -/
@[stacks 0B40 "part (5), the inequality deg(N) <= deg(L)"]
theorem invertibleCurveDegree_le_of_hom_ne_zero [IsCurve k f] [IsProper f]
    (hdim : topologicalKrullDim X ≤ 1) (N L : X.Modules)
    [hN : DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.property N]
    [hL : DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.property L]
    (φ : N ⟶ L) (hφ : φ ≠ 0) :
    invertibleCurveDegree k f hdim N ≤ invertibleCurveDegree k f hdim L := by
  have hnn := invertibleCurveDegree_nonneg_of_eval_top_ne_zero k f hdim
    (((DCAG.SheafOfModules.Tensor.sheafTensor
        ⟨X.toRingedSpace.presheaf, X.toRingedSpace.IsSheaf⟩).obj L).obj
        (tensorPowerModule N (-1)))
    (hL := isInvertible_tensorSheaf_tensorPowerModule_neg_one L N)
    (tensorInverseHomSection N L φ) (eval_top_tensorInverseHomSection_ne_zero N L φ hφ)
  rw [invertibleCurveDegree_tensorSheaf_tensorPowerModule_neg_one k f hdim N L] at hnn
  omega

/-- **A nonzero morphism of invertible modules of equal degree is an isomorphism**, on a proper
curve over a field. -/
@[stacks 0B40 "part (5), the equality case: the morphism is an isomorphism"]
theorem isIso_of_invertibleCurveDegree_eq_of_hom_ne_zero [IsCurve k f] [IsProper f]
    (hdim : topologicalKrullDim X ≤ 1) (N L : X.Modules)
    [hN : DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.property N]
    [hL : DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.property L]
    (φ : N ⟶ L) (hφ : φ ≠ 0)
    (heq : invertibleCurveDegree k f hdim N = invertibleCurveDegree k f hdim L) : IsIso φ := by
  have hdeg : @invertibleCurveDegree k _ X f _ hdim
      (((DCAG.SheafOfModules.Tensor.sheafTensor
          ⟨X.toRingedSpace.presheaf, X.toRingedSpace.IsSheaf⟩).obj L).obj
          (tensorPowerModule N (-1)))
      (isInvertible_tensorSheaf_tensorPowerModule_neg_one L N) ≤ 0 := by
    rw [invertibleCurveDegree_tensorSheaf_tensorPowerModule_neg_one k f hdim N L, heq]
    omega
  exact isIso_of_isIso_unitHomEquiv_symm_tensorInverseHomSection N L φ
    (isIso_unitHomEquiv_symm_of_invertibleCurveDegree_nonpos k f hdim
      (((DCAG.SheafOfModules.Tensor.sheafTensor
          ⟨X.toRingedSpace.presheaf, X.toRingedSpace.IsSheaf⟩).obj L).obj
          (tensorPowerModule N (-1)))
      (hL := isInvertible_tensorSheaf_tensorPowerModule_neg_one L N)
      (tensorInverseHomSection N L φ)
      (eval_top_tensorInverseHomSection_ne_zero N L φ hφ) hdeg)

end AlgebraicGeometry
