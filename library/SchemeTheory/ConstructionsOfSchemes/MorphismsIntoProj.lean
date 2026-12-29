/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MorphismsIntoProj.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.GradedAlgebra.VeroneseGrading
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorPowerCoherence
public import SchemeTheory.ConstructionsOfSchemes.CommonDegreeTwist.AffineSectionBasis
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjDegreeOpen
public import SchemeTheory.ConstructionsOfSchemes.GoodOpenClose.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveFromSections.Ratio
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjTwists.DegreeSection
public import SchemeTheory.Descent.SectionsPullbackComparison.PullbackSection
public import SchemeTheory.PropertiesOfSchemes.InvertiblePullback.Basic
public import SchemeTheory.PropertiesOfSchemes.SectionProduct.Basic

/-!
# Morphisms into Proj

Let `S` be a graded ring and `X = Proj(S)`. For an integer `d` the open subscheme
`U_d = ⋃_{f ∈ S_d} D₊(f) ⊆ X` carries invertible twists `𝒪_X(nd)` whose multiplication maps
are isomorphisms. A morphism `φ : Y ⟶ X` through `U_d` therefore pulls the canonical graded
map `S → ⨁_n Γ(X, 𝒪_X(n))` back to a graded map out of the Veronese subring `S^{(d)}`.

## Main definitions

* `DCAG.AlgebraicGeometry.MorphismsIntoProj.psiPullbackHom`: the degree-`n` component
  `S_{nd} → Γ(Y, φ⁎𝒪_X(nd))` of the map `ψ^d_φ`, and
  `DCAG.AlgebraicGeometry.MorphismsIntoProj.psiPullbackVeroneseHom`, the same map with the
  degree-`n` piece `(S^{(d)})_n` of the Veronese subring as its source.

## Main results

* `DCAG.AlgebraicGeometry.MorphismsIntoProj.isGoodOpen_degreeOpen`: `U_d` is a good open in
  the sense of Tag 01MU, so every twist `𝒪(nd)` restricts to an invertible sheaf on it and
  every multiplication map `𝒪(nd) ⊗ 𝒪(md) → 𝒪(nd + md)` restricts to an isomorphism.

## Implementation notes

The target of `psiPullbackHom` is `Γ(Y, φ⁎𝒪_X(nd))` rather than the degree-`n` piece
`Γ(Y, (φ⁎𝒪_X(d))^{⊗ n})` of `Γ_*(Y, φ⁎𝒪_X(d))`, so the graded ring map that
`StacksFrontier.AlgebraicGeometry.MorphismsIntoProjGradedRing` assembles from
`psiPullbackVeroneseHom`
is the twist-model form of Tag 01N7. The faithful form, with target the section ring of Tag 01CV
of `φ⁎𝒪_{U_d}(d)`, is `DCAG.AlgebraicGeometry.MorphismsIntoProj.psiPullbackSectionRing_spec` in
`StacksFrontier.AlgebraicGeometry.MorphismsIntoProjSectionRing`, and it carries the tag.

Identifying the two is now possible. The isomorphism `𝒪_{U_d}(d)^{⊗ n} ≅ 𝒪_{U_d}(nd)` is
`DCAG.AlgebraicGeometry.ProjTwistTensorPowDegreeOpen.thetaNat`, assembled from the
multiplication isomorphisms of `isGoodOpen_degreeOpen`, and pulling it back along `φ` is
`DCAG.RelativeVeryAmple.pullbackTensorPowModuleIso` composed with it. An earlier note here
said the restriction functor to an open subscheme is not known to be monoidal; that is false.
Restriction to an open is pullback along the open immersion, Tag 01CD at scheme level is
`DCAG.RelativeVeryAmple.pullbackTensorModulesIso`, and
`DCAG.PullbackTensorCoherence.pullbackTensorComparison_associator` — with its unitor
companions — shows `f⁎` to be monoidal with the canonical comparison as its tensorator.

The existing declarations are left as they stand, since the degreewise maps with the twist as
target are what the consumers of this file use; the faithful form of Tag 01N7 is beside them, in
`StacksFrontier.AlgebraicGeometry.MorphismsIntoProjSectionRing`.

**The global generation clause of Tag 01N7 does not wait on any of that**, and is proved below:
it is a statement about the degree-one piece alone, where the twist model and the tensor-power
model agree on the nose. The nonvanishing locus of the pullback of a global section is the
inverse image of its nonvanishing locus by Tag 0H78
(`DCAG.NonvanishingPullback.preimage_nonvanishingLocus`), the nonvanishing locus of the section
of `𝒪(d)` attached to `f ∈ S_d` is `D₊(f)` on the invertible locus by Tag 01MV
(`DCAG.AlgebraicGeometry.CommonDegreeTwist.mem_nonvanishingLocus_degreeSection_iff'`), and
`φ` lands in `U_d = ⋃_{f ∈ S_d} D₊(f)`, so the inverse images of the `D₊(f)` cover `Y`. For an
invertible sheaf a nonvanishing germ generates the stalk
(`DCAG.SectionProduct.exists_smul_Γgerm`), and `φ⁎𝒪_X(d)` is invertible because
`𝒪_{U_d}(d)` is — `isGoodOpen_degreeOpen` — and the inverse image of an invertible sheaf is
invertible by Tag 0B8L.

**`thetaNat` is now multiplicative in every bidegree.** The square relating the addition law of
the tensor powers of `𝒪_{U_d}(d)` to the canonical multiplication of the twists is
`DCAG.AlgebraicGeometry.ThetaMul.thetaNat_mul`, for arbitrary natural numbers `n` and `m`, with
`DCAG.AlgebraicGeometry.ThetaMul.theta_mul` the same statement at the degrees `d · n`; the
positive bidegrees come from the two associativity constraints
`DCAG.AlgebraicGeometry.ThetaMul.thetaStepNat_assoc` and `twistMulIsoNat_assoc` and the bidegree
`(n, 0)` from the two right unit laws `tensorPowModuleAddIso_zero_right` and
`twistMulIso_zero_right`. So the earlier note here, that the upgrade waits on the general-bidegree
compatibility and that unitality of the twist multiplication is unrecorded, is stale on both
counts.

The honest target is `DCAG.GradedSections.sectionRing` of `φ⁎𝒪_{U_d}(d)`, a graded commutative
ring by `DCAG.SectionRingGeometric.schemeSectionCommRing` with no further structure. Its product
is `DCAG.GradedSections.mul`, written through the addition law `DCAG.GradedSections.powAdd` of
the left-iterated powers by `DCAG.GradedSections.mul_eq`, on global sections by
`DCAG.SectionProduct.globalSection_mul` and on honest sections by
`DCAG.AlgebraicGeometry.ProjChartFromRatios.mulSections_globalSection`. On one scheme the two
addition laws now meet: `powAdd` is `AlgebraicGeometry.SheafOfModules.tensorPowAddIso` in
nonnegative degree, by `DCAG.GradedSections.powAddIso_hom` and
`AlgebraicGeometry.SheafOfModules.tensorPowAddIso_natCast`, and that is
`DCAG.Ample.tensorPowModuleAddIso` conjugated by the comparison of the two tensor products, by
`DCAG.AlgebraicGeometry.ThetaMul.addIsoSheaf_hom`.

**The pullback half of the square now holds.**
`DCAG.RelativeVeryAmple.pullbackTensorPowModuleIso_tensorPowModuleAddIso` says that
`DCAG.RelativeVeryAmple.pullbackTensorPowModuleIso` carries `DCAG.Ample.tensorPowModuleAddIso`
to the multiplication of the powers of the pullback, in every pair of nonnegative degrees. The
earlier note here — that this square exists only for
`DCAG.TensorPowerPullbackMul.pullbackPowModulesIso` and `powModulesAdd`, and that the monoidal
structure localizing the objectwise tensor product would have to be identified with the one whose
unit is `SheafOfModules.unit` first — is stale. The square is stated with the tensor product sheaf
of Tag 01CA, which is already the source of `tensorPowModuleAddIso` and both the source and target
of `DCAG.RelativeVeryAmple.pullbackTensorModulesIso`, so the powers of Tag 01CU enter only as
objects carrying a multiplication and no identification of structures is needed.

**The two descriptions of a global section of a pullback now meet.**
`DCAG.PullbackUnitSection.pullbackSectionHom_globalSection` says that for `f : 𝟙 ⟶ M` the
pullback of the global section of `f` along `j` — the unit of `j^* ⊣ j_*` evaluated on sections,
which is what `DCAG.AlgebraicGeometry.ProjChartRatioPullback.pullSection` is built from — is the
global section of `DCAG.PullbackUnitSection.unitPullback j ≫ j^*f`, a morphism out of the
monoidal unit again. Its content is the degree zero case
`DCAG.PullbackUnitSection.globalSection_unitPullback`: the structure-sheaf comparison of Tag
01CD carries the pullback of the section `1` to `1`. So a square of module morphisms can now be
evaluated on the sections the degreewise map produces, and the earlier note here — that nothing
identified the two — is stale.

**The faithful form is proved**, in `StacksFrontier.AlgebraicGeometry.MorphismsIntoProjSectionRing`,
and neither half of multiplicativity is missing any more. The *source* half — Tag 01N6 in the
tensor-power model — is
`DCAG.AlgebraicGeometry.ProjDegreeOpenUniversalTriple.universalVeroneseSections`, whose
multiplicativity is `DCAG.AlgebraicGeometry.ThetaMul.thetaNat_mul` read on the sections attached
to homogeneous elements. The *pullback* half is
`DCAG.AlgebraicGeometry.ProjChartPullbackCotensorator.pullSection_mulSections`, packaged as
`DCAG.AlgebraicGeometry.ProjTriplePullback.pullbackSections`. Both are stated for the product
`DCAG.AlgebraicGeometry.ProjChartFromRatios.mulSections` of honest global sections, which
`DCAG.AlgebraicGeometry.ProjChartFromRatios.mulSections_globalSection` identifies with the
product `DCAG.GradedSections.mul` of the section ring, so no transport of coherences between
`DCAG.AlgebraicGeometry.ThetaMul.schemeMonoidal` and
`DCAG.SheafInternalHom.schemeMonoidalCategory` is needed. The unit axiom is
`DCAG.AlgebraicGeometry.ProjTripleUnitSection.toFun_zero_eq_unitGlobal`.

## References

* [Stacks Project, Equation 01N5](https://stacks.math.columbia.edu/tag/01N5)
* [Stacks Project, Equation 01N7](https://stacks.math.columbia.edu/tag/01N7)
* [Stacks Project, Tag 01MU](https://stacks.math.columbia.edu/tag/01MU)
* [Stacks Project, Tag 01MP](https://stacks.math.columbia.edu/tag/01MP)
* [Stacks Project, Tag 01MV](https://stacks.math.columbia.edu/tag/01MV)
* [Stacks Project, Tag 0H78](https://stacks.math.columbia.edu/tag/0H78)
* [Stacks Project, Tag 0B8L](https://stacks.math.columbia.edu/tag/0B8L)
-/

@[expose] public noncomputable section

open CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry
open AlgebraicGeometry.Proj (degreeOpen)
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open DCAG.AlgebraicGeometry.ProjTwistSections

namespace DCAG.AlgebraicGeometry.MorphismsIntoProj

universe u w

variable {σ : Type w} {A : Type u} [CommRing A] [SetLike σ A]
  [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜]

/-! ### The open `U_d` -/

/-- The standard open of a homogeneous element of degree `d` lies in `U_d`, stated with the
degree-`d` element bundled as an element of `𝒜 d`. -/
theorem basicOpen_le_degreeOpen {d : ℕ} (f : 𝒜 d) :
    AlgebraicGeometry.Proj.basicOpen 𝒜 (f : A) ≤ degreeOpen 𝒜 d :=
  AlgebraicGeometry.Proj.basicOpen_le_degreeOpen 𝒜 f.2

/-- `U_d` lies in Tag 01MU's invertible locus `W_d`: each `D₊(f)` with `f` of degree `d` is one
of the opens `D₊(f g)` with `deg f = deg g + d`, taking `g = 1`. -/
theorem degreeOpen_le_whereInvertible (d : ℕ) :
    degreeOpen 𝒜 d ≤ ProjInvertibleLocus.whereInvertible 𝒜 d := by
  rw [GoodOpenClose.whereInvertible_eq_iSup_basicOpen_mul 𝒜 d]
  refine iSup_le fun f ↦ ?_
  let f' : 𝒜 (0 + d) := ⟨(f : A), by simp⟩
  let g : 𝒜 0 := ⟨1, SetLike.one_mem_graded 𝒜⟩
  calc
    AlgebraicGeometry.Proj.basicOpen 𝒜 (f : A)
        = AlgebraicGeometry.Proj.basicOpen 𝒜 ((f' : A) * (g : A)) := by simp [f', g]
    _ ≤ ⨆ (e : ℕ) (x : 𝒜 (e + d)) (y : 𝒜 e),
        AlgebraicGeometry.Proj.basicOpen 𝒜 ((x : A) * (y : A)) :=
      le_iSup_of_le 0 <| le_iSup_of_le f' <| le_iSup_of_le g le_rfl

/-- **The twists behave on `U_d`.** `U_d` is a good open in the sense of Tag 01MU: every twist
`𝒪(nd)` restricts to an invertible sheaf on it and every multiplication map between such
twists restricts to an isomorphism. -/
theorem isGoodOpen_degreeOpen (d : ℕ) :
    ProjInvertibleLocus.IsGoodOpen 𝒜 d (degreeOpen 𝒜 d) :=
  (GoodOpenClose.isGoodOpen_iff_le_whereInvertible 𝒜 d _).mpr
    (degreeOpen_le_whereInvertible 𝒜 d)

/-- The twist `𝒪_{U_d}(nd)` is an invertible sheaf on `U_d`. -/
theorem isInvertible_pullback_twistingSheaf_degreeOpen (d : ℕ) (n : ℤ) :
    SheafOfModules.IsInvertible (degreeOpen 𝒜 d).toScheme.presheaf
      (degreeOpen 𝒜 d).toScheme.ringCatSheaf.2
      ((Scheme.Modules.pullback (degreeOpen 𝒜 d).ι).obj
        (twistingSheaf 𝒜 ((d : ℤ) * n))) :=
  (isGoodOpen_degreeOpen 𝒜 d).1 n

/-! ### The pullback of the canonical graded map -/

section Pullback

variable {Y : Scheme.{u}} {d : ℕ}

/-- A morphism into the open subscheme `U_d`, read as a morphism into `Proj(S)`. -/
abbrev toProj (φ : Y ⟶ (degreeOpen 𝒜 d).toScheme) : Y ⟶ AlgebraicGeometry.Proj 𝒜 :=
  φ ≫ (degreeOpen 𝒜 d).ι

/-- The pullback `φ⁎𝒪_X(m)` of a twist along a morphism through `U_d`. -/
abbrev pullbackTwist (φ : Y ⟶ (degreeOpen 𝒜 d).toScheme) (m : ℤ) : Y.Modules :=
  (Scheme.Modules.pullback (toProj 𝒜 φ)).obj (twistingSheaf 𝒜 m)

/-- **Equation 27.12.0.3, in degree `n`.** The degree-`n` component of `ψ^d_φ`: a homogeneous
element of `S` of degree `nd` is sent to the pullback along `φ` of the global section of
`𝒪_X(nd)` it defines. -/
def psiPullbackHom (φ : Y ⟶ (degreeOpen 𝒜 d).toScheme) (n : ℕ) :
    𝒜 (n * d) →+ (pullbackTwist 𝒜 φ ((n * d : ℕ) : ℤ)).val.obj (op (⊤ : Y.Opens)) :=
  AddMonoidHom.mk'
    (fun a => pullbackSectionHom (toProj 𝒜 φ) (twistingSheaf 𝒜 ((n * d : ℕ) : ℤ)) ⊤ ⊤
      (by simp) (degreeSection 𝒜 (n * d) a))
    (fun a b => by
      rw [show degreeSection 𝒜 (n * d) (a + b) =
          degreeSection 𝒜 (n * d) a + degreeSection 𝒜 (n * d) b from
        map_add (degreeSectionHom 𝒜 (n * d)) a b]
      exact map_add _ _ _)

end Pullback

end DCAG.AlgebraicGeometry.MorphismsIntoProj

end
