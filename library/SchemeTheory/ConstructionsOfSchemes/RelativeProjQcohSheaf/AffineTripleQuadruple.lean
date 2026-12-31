/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjQcohSheaf/AffineTripleQuadruple.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjTriplePullback
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.AffineTripleSections
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.AffineVeronese
public import SchemeTheory.ConstructionsOfSchemes.TwistTensor.UniversalVeroneseSections

/-!
# The quadruple of a triple over an affine base

Let `S` be affine, `𝒜` a graded `𝒪_S`-algebra with quasi-coherent pieces, `A` its graded
ring of global sections and `U_d` the union of the opens `D₊(f)` of `Proj A` with `f` of degree
`d`.  A triple over `T` is an invertible module `L` with a graded map `ψ` from `A^{(d)}` to its ring
of sections whose values in degree one generate `L`.  It gives a quadruple with the same module, and
the graded map that the quadruple induces is `ψ`.

## Main definitions

* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.AffineTripleSections.quadruple`: the quadruple of a
  triple.
* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.AffineTripleSections.quadrupleOfHom` and
  `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.AffineTripleSections.fdOfHom`: the quadruple of a
  morphism `T ⟶ U_d`, and its class in `F_d(T)`.

## Main results

* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.AffineTripleSections.veroneseSections_twisting`: the
  graded map induced by the quadruple of a triple is that of the triple.

## References

* [Stacks Project, Tag 01NU](https://stacks.math.columbia.edu/tag/01NU)
* [Stacks Project, Tag 01N4](https://stacks.math.columbia.edu/tag/01N4)
* [Stacks Project, Tag 01NS](https://stacks.math.columbia.edu/tag/01NS)
* [Stacks Project, Tag 01NN](https://stacks.math.columbia.edu/tag/01NN)
* [Stacks Project, Tag 01N9](https://stacks.math.columbia.edu/tag/01N9)
* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite
open AlgebraicGeometry
open DCAG.AlgebraicGeometry.CoherentMulSections (powCompare powCompare_inv_app_hom_app)
open DCAG.AlgebraicGeometry.MorphismToProjUniversal (psiSection)
open DCAG.AlgebraicGeometry.ProjChartFromRatios (VeroneseSections)
open DCAG.AlgebraicGeometry.RelativeProjBridge
open DCAG.NonvanishingOpen (nonvanishingOpen)

universe u

namespace DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.AffineTripleSections

attribute [local instance] DCAG.SheafOfModules.monoidalCategoryPresheafOfModules
  DCAG.SheafOfModules.symmetricCategoryPresheafOfModules
  DCAG.SheafInternalHom.isMonoidal_localIso
  DCAG.SheafInternalHom.isLocalization_sheafify DCAG.SheafInternalHom.monoidalCategory
  DCAG.SheafInternalHom.sheafifyMonoidal DCAG.SheafInternalHom.braidedCategory
  DCAG.SheafInternalHom.schemeMonoidalCategory
  DCAG.SectionRingGeometric.schemeBraidedCategory

attribute [local instance] DCAG.Algebraization.sectionsModuleΓ
  DCAG.Algebraization.sectionsModuleΓSheaf DCAG.Algebraization.sectionsSMulCommClassΓ
  DCAG.Algebraization.sectionsModuleΓPresheaf
  DCAG.Algebraization.sectionsModuleΓSheafPresheaf
  DCAG.Algebraization.sectionsModuleΓSheafVal

variable {T S : Scheme.{u}} (B : SheafGradedAlgebra S) {d : ℕ}
  {L : SheafOfModules.{u} (DCAG.RingedSpace.structureRingSheaf T.toRingedSpace)}
  [DCAG.Ample.IsInvertibleModule T L]
  (ψ : VeroneseSections (B.grading (⊤ : S.Opens)) d L)
  (hgen : (⨆ g : B.grading (⊤ : S.Opens) d,
    nonvanishingOpen T L (psiSection (B.grading (⊤ : S.Opens)) ψ g)) = ⊤)

/-- Restriction of a section along the equality `f⁻¹(S) = T` is the identity. -/
theorem restrict_preimage_top (f : T ⟶ S) (i : ℤ)
    (z : Γ((laurent L).piece i,
      (RingedSpaceModuleAdjunction.opensMap (ringedSpaceHom f)).obj
        (⊤ : Opens S.toRingedSpace.carrier))) :
    ((laurent L).piece i).val.restrictₛₗ
        (eqToHom (congrArg op (Twisting.preimage_top f))) z = z :=
  (PresheafOfModules.restrictₛₗ_apply ((laurent L).piece i).val _ z).trans
    (ConcreteCategory.congr_hom
      (((laurent L).piece i).val.map_id (op (⊤ : Opens T.toRingedSpace.carrier))) z)

/-- The graded map `f^*𝒜^{(d)} ⟶ ⨁ L^{⊗ n}` of a triple induces the given maps on global sections.
-/
theorem globalSectionHom_twisting [IsAffine S] (hd : 0 < d) (i : ℤ)
    (x : Γ(AffineTwisting.pieceMod (situationAlgebra B) (i * (d : ℤ)), ⊤)) :
    Twisting.globalSectionHom (twisting B ψ hgen hd) i x
      = sectionsMapInt B ψ hgen i x := by
  change ((laurent L).piece i).val.restrictₛₗ
      (eqToHom (congrArg op (Twisting.preimage_top (structureHom B ψ hgen))))
      (Twisting.sectionHom (twisting B ψ hgen hd) i
        (op (⊤ : Opens S.toRingedSpace.carrier)) x) = _
  exact (congrArg (((laurent L).piece i).val.restrictₛₗ
        (eqToHom (congrArg op (Twisting.preimage_top (structureHom B ψ hgen)))))
      (twisting_app_pullbackUnit B ψ hgen hd i x)).trans
    (restrict_preimage_top (structureHom B ψ hgen) i _)

/-- The graded map induced by the quadruple of a triple is `ψ` in each degree. -/
theorem veroneseRaw_twisting [IsAffine S] (hd : 0 < d) (n : ℕ)
    (x : B.sectionPieces ⊤ (n * d)) :
    veroneseRaw (twisting B ψ hgen hd) n x = ψ.toFun n (B.ofGrading ⊤ (n * d) x) :=
  (congrArg (fun z ↦ (powCompare L n).inv.app ⊤ z)
      (globalSectionHom_twisting B ψ hgen hd (n : ℤ) x)).trans
    (powCompare_inv_app_hom_app L n _)

omit [DCAG.Ample.IsInvertibleModule T L] in
private theorem veroneseSections_ext
    {X Y : VeroneseSections (B.grading (⊤ : S.Opens)) d L}
    (h : ∀ n, X.toFun n = Y.toFun n) : X = Y := by
  cases X with
  | mk tx hx =>
    cases Y with
    | mk ty hy =>
      have htx : tx = ty := funext h
      subst htx
      rfl

/-- The graded map induced by the quadruple of a triple is `ψ`. -/
theorem veroneseSections_twisting [IsAffine S] (hd : 0 < d) :
    veroneseSections (twisting B ψ hgen hd) = ψ :=
  veroneseSections_ext B fun n ↦ AddMonoidHom.ext fun a ↦
    (veroneseRaw_twisting B ψ hgen hd n ((a : B.sectionRing ⊤) (n * d))).trans
      (congrArg (ψ.toFun n) (Subtype.ext (B.of_component (⊤ : S.Opens) a)))

/-- The sections of `L` given in degree one by the triple and by its quadruple do not vanish on the
same open. -/
theorem nonvanishingOpen_degreeOneSectionHom_twisting [IsAffine S] (hd : 0 < d)
    (b : B.sectionPieces ⊤ d) :
    nonvanishingOpen T L (psiSection (B.grading (⊤ : S.Opens)) ψ (B.ofGrading ⊤ d b))
      = nonvanishingOpen T L (Twisting.degreeOneSectionHom (twisting B ψ hgen hd) b) :=
  (congrArg (fun χ : VeroneseSections (B.grading (⊤ : S.Opens)) d L ↦
      nonvanishingOpen T L (psiSection (B.grading (⊤ : S.Opens)) χ (B.ofGrading ⊤ d b)))
    (veroneseSections_twisting B ψ hgen hd).symm).trans
    (nonvanishingOpen_psiSection_veroneseSections (twisting B ψ hgen hd) b)

/-- The opens on which the sections given in degree one do not vanish cover `T`. -/
theorem iSup_nonvanishingOpen_degreeOneSectionHom_eq_top [IsAffine S] (hd : 0 < d) :
    (⨆ b : ((situationAlgebra B).piece ((d : ℕ) : ℤ)).val.obj
        (op (⊤ : Opens S.toRingedSpace.carrier)),
      nonvanishingOpen T L
        (Twisting.degreeOneSectionHom (twisting B ψ hgen hd) b)) = ⊤ :=
  top_unique (le_of_eq_of_le hgen.symm (iSup_le fun g ↦
    le_iSup_of_le ((g : B.sectionRing ⊤) d) (le_of_eq
      (Eq.trans
        (congrArg (fun z ↦ nonvanishingOpen T L (psiSection (B.grading (⊤ : S.Opens)) ψ z))
          (Subtype.ext (B.of_component (⊤ : S.Opens) g)).symm)
        (nonvanishingOpen_degreeOneSectionHom_twisting B ψ hgen hd
          ((g : B.sectionRing ⊤) d))))))

/-- The quadruple of a triple over an affine base ([Stacks, Tag 01NU]). -/
def quadruple [IsAffine S] (hd : 0 < d) :
    Quadruple (structureHom B ψ hgen) (situationAlgebra B) (d : ℤ) :=
  AffineTwisting.quadrupleOfTwisting (structureHom B ψ hgen) (situationAlgebra B) (d : ℤ) L
    (twisting B ψ hgen hd) (iSup_nonvanishingOpen_degreeOneSectionHom_eq_top B ψ hgen hd)

/-- The invertible module of the quadruple of a triple is that of the triple. -/
@[simp]
theorem quadruple_L [IsAffine S] (hd : 0 < d) : (quadruple B ψ hgen hd).L = L := rfl

/-- The graded map of the quadruple of a triple is `twisting`. -/
@[simp]
theorem quadruple_twisting [IsAffine S] (hd : 0 < d) :
    (quadruple B ψ hgen hd).twisting = twisting B ψ hgen hd := rfl

section OfHom

open _root_.AlgebraicGeometry.Proj (degreeOpen)
open DCAG.AlgebraicGeometry.ProjDegreeOpenRepresents (universalTwist)
open DCAG.AlgebraicGeometry.ProjDegreeOpenUniversalTriple (universalVeroneseSections
  iSup_nonvanishingOpen_psiSection_universalVeroneseSections_eq_top)
open DCAG.AlgebraicGeometry.ProjTriplePullback (pullbackSections
  iSup_nonvanishingOpen_pullbackSections)

variable (φ : T ⟶ (degreeOpen (B.grading (⊤ : S.Opens)) d).toScheme)

/-- The pullback along `φ : T ⟶ U_d` of the graded map of the universal family on `U_d`,
`universalVeroneseSections`. -/
def pullbackUniversalSections :
    VeroneseSections (B.grading (⊤ : S.Opens)) d
      ((Scheme.Modules.pullback φ).obj (universalTwist (B.grading (⊤ : S.Opens)) d)) :=
  pullbackSections (B.grading (⊤ : S.Opens))
    (universalVeroneseSections (B.grading (⊤ : S.Opens)) d) φ

/-- The pullback of the universal family is generated in degree one. -/
theorem iSup_nonvanishingOpen_pullbackUniversalSections :
    (⨆ f : B.grading (⊤ : S.Opens) d,
      nonvanishingOpen T
        ((Scheme.Modules.pullback φ).obj (universalTwist (B.grading (⊤ : S.Opens)) d))
        (psiSection (B.grading (⊤ : S.Opens)) (pullbackUniversalSections B φ) f)) = ⊤ :=
  iSup_nonvanishingOpen_pullbackSections (B.grading (⊤ : S.Opens))
    (universalVeroneseSections (B.grading (⊤ : S.Opens)) d) φ
    (iSup_nonvanishingOpen_psiSection_universalVeroneseSections_eq_top
      (B.grading (⊤ : S.Opens)) d)

/-- The quadruple of a morphism `T ⟶ U_d`: that of the pullback of the universal family. -/
def quadrupleOfHom [IsAffine S] (hd : 0 < d) :
    Quadruple (structureHom B (pullbackUniversalSections B φ)
        (iSup_nonvanishingOpen_pullbackUniversalSections B φ)) (situationAlgebra B) (d : ℤ) :=
  quadruple B (pullbackUniversalSections B φ)
    (iSup_nonvanishingOpen_pullbackUniversalSections B φ) hd

/-- The class in `F_d(T)` of the quadruple of a morphism `T ⟶ U_d`. -/
def fdOfHom [IsAffine S] (hd : 0 < d) : Fd (situationAlgebra B) (d : ℤ) T :=
  Fd.mk _ (quadrupleOfHom B φ hd)

/-- The structure morphism of the class of a morphism `T ⟶ U_d`. -/
@[simp]
theorem fdOfHom_fst [IsAffine S] (hd : 0 < d) :
    (fdOfHom B φ hd).1 = structureHom B (pullbackUniversalSections B φ)
      (iSup_nonvanishingOpen_pullbackUniversalSections B φ) := rfl

end OfHom

end DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.AffineTripleSections
