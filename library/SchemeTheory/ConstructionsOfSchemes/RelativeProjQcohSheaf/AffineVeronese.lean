/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjQcohSheaf/AffineVeronese.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.Constructions.CoherentMulSections
public import SchemeTheory.ConstructionsOfSchemes.Constructions.MorphismToProjUniversal
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjDegreeOpenRepresents
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.AffineGeneration
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.TripleComparisonSectionRing
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.Union
public import SchemeTheory.ConstructionsOfSchemes.TwistPullbackRatio.Basic

/-!
# The graded map induced by a quadruple on the ring of global sections

Let `𝒜` be a graded algebra on a scheme `S` and `T` a scheme over `S`.  Let `A` be the
graded ring of global sections of `𝒜`.  The graded map `ψ` of a quadruple over `T` induces a graded
map from `A^{(d)}` to the ring of sections of `L`.  If `S` is affine and the pieces of `𝒜` are
quasi-coherent, its values in degree one generate `L`.

## Main definitions

* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.veroneseSections`: the induced graded map.

## Main results

* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.Quadruple.iSup_nonvanishingOpen_psiSection_eq_top`:
  generation in degree one.

## References

* [Stacks Project, Tag 01NU](https://stacks.math.columbia.edu/tag/01NU)
* [Stacks Project, Tag 01N9](https://stacks.math.columbia.edu/tag/01N9)
* [Stacks Project, Tag 01N4](https://stacks.math.columbia.edu/tag/01N4)
* [Stacks Project, Tag 01NS](https://stacks.math.columbia.edu/tag/01NS)
* [Stacks Project, Tag 01NN](https://stacks.math.columbia.edu/tag/01NN)
* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite
open AlgebraicGeometry DCAG.RingedSpace
open AlgebraicGeometry.Proj (degreeOpen)
open DCAG.AlgebraicGeometry.RelativeProjBridge
open DCAG.AlgebraicGeometry.MorphismsIntoProj
open DCAG.AlgebraicGeometry.MorphismToProjUniversal
open DCAG.AlgebraicGeometry.ProjChartFromRatios
open DCAG.AlgebraicGeometry.CoherentMulSections
open DCAG.NonvanishingOpen (nonvanishingOpen)

universe u

namespace DCAG.AlgebraicGeometry.RelativeProjQcohSheaf

attribute [local instance] DCAG.SheafOfModules.monoidalCategoryPresheafOfModules
  DCAG.SheafOfModules.symmetricCategoryPresheafOfModules
  DCAG.SheafInternalHom.isMonoidal_localIso
  DCAG.SheafInternalHom.isLocalization_sheafify DCAG.SheafInternalHom.monoidalCategory
  DCAG.SheafInternalHom.sheafifyMonoidal DCAG.SheafInternalHom.braidedCategory
  DCAG.SheafInternalHom.schemeMonoidalCategory
  DCAG.SectionRingGeometric.schemeBraidedCategory

variable {T S : Scheme.{u}} {f : T ⟶ S} {B : SheafGradedAlgebra S} {d : ℕ}
  {L : T.Modules} [DCAG.Ample.IsInvertibleModule T L]

/-- An element of degree `n` of the ring of sections is the image of its component of degree `n`. -/
theorem of_component {n : ℕ} (a : B.grading (⊤ : S.Opens) n) :
    DirectSum.of (B.sectionPieces ⊤) n ((a : B.sectionRing ⊤) n) = (a : B.sectionRing ⊤) := by
  obtain ⟨y, hy⟩ := a.2
  rw [← hy, DirectSum.of_eq_same]

/-- The inclusion of a homogeneous section of degree `i = j` into the ring of sections is that of
its component of degree `j`. -/
theorem of_eq_of_apply {i j : ℕ} (hij : i = j) (w : B.sectionPieces ⊤ i) :
    DirectSum.of (B.sectionPieces ⊤) i w
      = DirectSum.of (B.sectionPieces ⊤) j (DirectSum.of (B.sectionPieces ⊤) i w j) := by
  subst hij
  rw [DirectSum.of_eq_same]

/-- If a section `w` of degree `i` and a section `z` of degree `j` have the same image in the ring
of sections and `i = j`, then `𝒜_i ≅ 𝒜_j` sends `w` to `z`. -/
theorem eqToHom_piece_app_eq {i j : ℕ} (hij : i = j)
    (p : (situationAlgebra B).piece ((i : ℕ) : ℤ)
      = (situationAlgebra B).piece ((j : ℕ) : ℤ))
    (w : B.sectionPieces ⊤ i) (z : B.sectionPieces ⊤ j)
    (hz : DirectSum.of (B.sectionPieces ⊤) i w = DirectSum.of (B.sectionPieces ⊤) j z) :
    (eqToHom p).val.app (op (⊤ : Opens S.toRingedSpace.carrier)) w = z := by
  subst hij
  have hw : w = z := by
    have h := congrArg (fun u : B.sectionRing ⊤ ↦ u i) hz
    simpa using h
  subst hw
  rfl

/-- The map from the global sections of `𝒜_{nd}` to those of the iterated tensor power of `L`
induced by `ψ`. -/
def veroneseRaw (ψ : Twisting f (situationAlgebra B) (d : ℤ) L) (n : ℕ)
    (x : B.sectionPieces ⊤ (n * d)) : Γ(MonoidalCategory.tensorPow L n, ⊤) :=
  (powCompare L n).inv.app ⊤ (sectionRingHom ψ n x)

/-- The map `veroneseRaw ψ n`, as an additive map. -/
def veroneseRawHom (ψ : Twisting f (situationAlgebra B) (d : ℤ) L) (n : ℕ) :
    B.sectionPieces ⊤ (n * d) →+ Γ(MonoidalCategory.tensorPow L n, ⊤) :=
  AddMonoidHom.mk' (veroneseRaw ψ n) fun x y ↦
    (congrArg (fun z ↦ (powCompare L n).inv.app ⊤ z)
      (map_add (sectionRingHom ψ n) x y)).trans (map_add _ _ _)

/-- The maps `veroneseRaw` are multiplicative. -/
theorem mulSections_veroneseRaw (ψ : Twisting f (situationAlgebra B) (d : ℤ) L) (n m : ℕ)
    (x : B.sectionPieces ⊤ (n * d)) (y : B.sectionPieces ⊤ (m * d))
    (z : B.sectionPieces ⊤ ((n + m) * d))
    (hz : DirectSum.of (B.sectionPieces ⊤) (n * d + m * d)
          (GradedMonoid.GMul.mul x y)
        = DirectSum.of (B.sectionPieces ⊤) ((n + m) * d) z) :
    mulSections L (veroneseRaw ψ n x) (veroneseRaw ψ m y) = veroneseRaw ψ (n + m) z := by
  have key : (eqToHom (congrArg (situationAlgebra B).piece
        (by ring : (n : ℤ) * (d : ℤ) + (m : ℤ) * (d : ℤ)
          = ((n : ℤ) + (m : ℤ)) * (d : ℤ)))).val.app
      (op (⊤ : Opens S.toRingedSpace.carrier))
      (((situationAlgebra B).mul ((n : ℤ) * (d : ℤ)) ((m : ℤ) * (d : ℤ))).app
        (op (⊤ : Opens S.toRingedSpace.carrier)) x y) = z :=
    eqToHom_piece_app_eq ((add_mul n m d).symm) _ _ z hz
  refine (mulSections_mulBilinear L n m (sectionRingHom ψ n x) (sectionRingHom ψ m y)).trans ?_
  exact congrArg (fun w ↦ (powCompare L (n + m)).inv.app ⊤ w)
    ((ψ.globalSectionHom_mul (n : ℤ) (m : ℤ) x y).trans
      (congrArg (fun w ↦ ψ.globalSectionHom ((n : ℤ) + (m : ℤ)) w) key))

/-- The graded map from `A^{(d)}` to the ring of sections of `L` induced by `ψ`
([Stacks, Tag 01NU]). -/
def veroneseSections (ψ : Twisting f (situationAlgebra B) (d : ℤ) L) :
    VeroneseSections (B.grading (⊤ : S.Opens)) d L where
  toFun n := AddMonoidHom.mk'
    (fun a ↦ veroneseRaw ψ n ((a : B.sectionRing ⊤) (n * d)))
    fun a b ↦ map_add (veroneseRawHom ψ n) ((a : B.sectionRing ⊤) (n * d))
      ((b : B.sectionRing ⊤) (n * d))
  map_mul n m a b ab hab := by
    have ha := of_component a
    have hb := of_component b
    have hab' : DirectSum.of (B.sectionPieces ⊤) (n * d + m * d)
          (GradedMonoid.GMul.mul ((a : B.sectionRing ⊤) (n * d))
            ((b : B.sectionRing ⊤) (m * d)))
        = (ab : B.sectionRing ⊤) :=
      (DirectSum.of_mul_of _ _).symm.trans
        (((congrArg (fun u : B.sectionRing ⊤ ↦
              u * DirectSum.of (B.sectionPieces ⊤) (m * d)
                ((b : B.sectionRing ⊤) (m * d))) ha).trans
          (congrArg (fun v : B.sectionRing ⊤ ↦ (a : B.sectionRing ⊤) * v) hb)).trans hab.symm)
    have hz := (of_eq_of_apply ((add_mul n m d).symm)
        (GradedMonoid.GMul.mul ((a : B.sectionRing ⊤) (n * d))
          ((b : B.sectionRing ⊤) (m * d)))).trans
      (congrArg (fun u : B.sectionRing ⊤ ↦
        DirectSum.of (B.sectionPieces ⊤) ((n + m) * d) (u ((n + m) * d))) hab')
    exact (mulSections_veroneseRaw ψ n m _ _ _ hz).symm

/-- The tensor power `L^{⊗ 1}`, as a module on the scheme `T`. -/
def onePowModule (L : T.Modules) [DCAG.Ample.IsInvertibleModule T L] : T.Modules :=
  (laurent L).piece 1

/-- The isomorphism `L^{⊗ 1} ≅ L` of modules on the scheme `T`. -/
def onePowIso (L : T.Modules) [DCAG.Ample.IsInvertibleModule T L] : onePowModule L ≅ L :=
  letI := DCAG.SheafOfModules.isEquivalence_tensorRightFunctor_of_isInvertible
    T.toRingedSpace.presheaf (isSheafStruct T) L
  DCAG.SheafOfModules.TensorPower.tensorPowerOneIso T.toRingedSpace.presheaf
    (isSheafStruct T) L

/-- The image under `ψ` of a global section of `𝒜_d`, as a section of `L^{⊗ 1}`. -/
def degreeOneLaurentSection (ψ : Twisting f (situationAlgebra B) (d : ℤ) L)
    (b : B.sectionPieces ⊤ d) : Γ(onePowModule L, ⊤) :=
  ψ.globalSectionHom 1 ((eqToHom (congrArg (situationAlgebra B).piece
    (one_mul ((d : ℕ) : ℤ)).symm)).val.app (op (⊤ : Opens S.toRingedSpace.carrier)) b)

/-- The isomorphism `L^{⊗ 1} ≅ L` sends `degreeOneLaurentSection ψ b` to `ψ(b)`. -/
theorem onePowIso_hom_app_degreeOneLaurentSection
    (ψ : Twisting f (situationAlgebra B) (d : ℤ) L) (b : B.sectionPieces ⊤ d) :
    (onePowIso L).hom.app ⊤ (degreeOneLaurentSection ψ b) = ψ.degreeOneSectionHom b := rfl

/-- The value of the induced graded map in degree one, in terms of `degreeOneLaurentSection`. -/
theorem pow_veroneseSections_one (ψ : Twisting f (situationAlgebra B) (d : ℤ) L)
    {a : B.grading (⊤ : S.Opens) d} (b : B.sectionPieces ⊤ d)
    (hab : (a : B.sectionRing ⊤) = DirectSum.of (B.sectionPieces ⊤) d b) :
    (veroneseSections ψ).pow a.2 1
      = (powCompare L 1).inv.app ⊤ (degreeOneLaurentSection ψ b) := by
  have hq : DirectSum.of (B.sectionPieces ⊤) d b (1 * d)
      = (eqToHom (congrArg (situationAlgebra B).piece
          (one_mul ((d : ℕ) : ℤ)).symm)).val.app
            (op (⊤ : Opens S.toRingedSpace.carrier)) b :=
    (eqToHom_piece_app_eq ((one_mul d).symm) _ b _
      (of_eq_of_apply ((one_mul d).symm) b)).symm
  change veroneseRaw ψ 1 (((a : B.sectionRing ⊤) ^ 1) (1 * d))
      = veroneseRaw ψ 1 ((eqToHom (congrArg (situationAlgebra B).piece
          (one_mul ((d : ℕ) : ℤ)).symm)).val.app
            (op (⊤ : Opens S.toRingedSpace.carrier)) b)
  exact congrArg (fun w : B.sectionPieces ⊤ (1 * d) ↦ veroneseRaw ψ 1 w)
    ((congrArg (fun u : B.sectionRing ⊤ ↦ u (1 * d))
      ((congrArg (fun u : B.sectionRing ⊤ ↦ u ^ 1) hab).trans
        (pow_one (DirectSum.of (B.sectionPieces ⊤) d b)))).trans hq)

/-- The section of `L` that the induced graded map gives in degree one does not vanish exactly where
`ψ(b)` does not. -/
theorem nonvanishingOpen_psiSection_veroneseSections
    (ψ : Twisting f (situationAlgebra B) (d : ℤ) L) (b : B.sectionPieces ⊤ d) :
    nonvanishingOpen T L (psiSection (B.grading (⊤ : S.Opens)) (veroneseSections ψ)
        ⟨DirectSum.of (B.sectionPieces ⊤) d b, B.of_mem_grading (⊤ : S.Opens) b⟩)
      = nonvanishingOpen T L (ψ.degreeOneSectionHom b) := by
  rw [nonvanishingOpen_psiSection, pow_veroneseSections_one ψ b rfl,
    ← onePowIso_hom_app_degreeOneLaurentSection ψ b]
  refine Opens.ext ?_
  rw [DCAG.NonvanishingOpen.coe_nonvanishingOpen,
    DCAG.NonvanishingOpen.coe_nonvanishingOpen,
    DCAG.Ample.nonvanishingLocus_congr (onePowIso L) _]
  exact DCAG.Ample.nonvanishingLocus_congr (powCompare L 1).symm _

/-- If `S` is affine and the pieces of `𝒜` are quasi-coherent, the values in degree one of the
graded map induced by a quadruple generate `L`. -/
theorem Quadruple.iSup_nonvanishingOpen_psiSection_eq_top [IsAffine S]
    (hqc : ∀ n : ℤ, ((situationAlgebra B).piece n).IsQuasicoherent)
    (P : Quadruple f (situationAlgebra B) (d : ℤ)) :
    (⨆ a : B.grading (⊤ : S.Opens) d, nonvanishingOpen T P.L
        (psiSection (B.grading (⊤ : S.Opens)) (veroneseSections P.twisting) a)) = ⊤ := by
  refine top_unique ?_
  rw [← Quadruple.iSup_nonvanishingOpen_eq_top hqc P]
  refine iSup_le fun b ↦ le_iSup_of_le ⟨DirectSum.of (B.sectionPieces ⊤) d b,
    B.of_mem_grading (⊤ : S.Opens) b⟩ (le_of_eq ?_)
  exact (nonvanishingOpen_psiSection_veroneseSections P.twisting b).symm

end DCAG.AlgebraicGeometry.RelativeProjQcohSheaf
