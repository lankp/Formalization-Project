/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.AlgebraicSpace.Supported.Basic
import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.MayerVietoris
import StacksFrontier.AlgebraicGeometry.Spaces.EtaleModuleExtensionByZero
import StacksFrontier.AlgebraicGeometry.Spaces.QuasicoherentDerivedEtalePullback
import StacksFrontier.AlgebraicGeometry.Spaces.DerivedSupportEtaleRestriction
import StacksFrontier.AlgebraicGeometry.Spaces.CompactGeneration.SquareLocality
import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.PushforwardOfSupportedPerfect
import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.SupportedOnComplement
import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.InductionPrinciple.QcqsInduction
import StacksFrontier.AlgebraicGeometry.Spaces.QuasiCompactSupport
import StacksFrontier.AlgebraicGeometry.Spaces.SpectralPoints
import StacksFrontier.AlgebraicGeometry.Spaces.QuasiCompactQuasiSeparatedOverAffine
import StacksFrontier.AlgebraicGeometry.Spaces.Morphisms.QuasiCompact
import StacksFrontier.AlgebraicGeometry.Spaces.Affine
import StacksFrontier.AlgebraicGeometry.Spaces.ElementaryDistinguishedSquareSubmodules
import StacksFrontier.AlgebraicGeometry.Duality.KoszulTruncatedOrthogonality
import StacksFrontier.AlgebraicGeometry.Duality.KoszulOrthogonality.Abstract
import StacksFrontier.CategoryTheory.Sites.Cohomology.Modules.GlobalSectionLinear
import StacksFrontier.RingTheory.Dualizing.MapDerivedCategory
import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleDerivedModulePullbackEtale
import StacksFrontier.AlgebraicGeometry.Spaces.CompactGeneration.KoszulDetection
import StacksFrontier.AlgebraicGeometry.Spaces.CompactGeneration.UnitLocus
import StacksFrontier.AlgebraicGeometry.Spaces.CompactGeneration.GenerationStep
import StacksFrontier.AlgebraicGeometry.Spaces.CompactGeneration.AffineLift
import StacksFrontier.AlgebraicGeometry.Spaces.CompactGeneration.SquareQcqs
import StacksFrontier.AlgebraicGeometry.Spaces.CompactGeneration.ExcisionDerived
import StacksFrontier.AlgebraicGeometry.Spaces.DerivedPushforwardEtaleBaseChange
import StacksFrontier.AlgebraicGeometry.Spaces.QuasicoherentDerivedDirectImage
import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.PerfectRetract
import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.ApproximationSquareGeometry
import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.SupportedPerfectGenerator
import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.ApproximationExtensionByZero
import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.PerfectSupportedExtension
import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.SupportedLiftTransport

/-!
# Koszul objects on an algebraic space

The Koszul objects of `FourierMukai/AlgebraicSpace/Supported/Detecting.lean`, which proves the
supported form of Stacks 0GFI ((7) ⇒ (1)) on `D_{QCoh,T}(𝒪_X)` (GL26 Lemma A.9,
`lem:preferred_eq_class`, preferred-class clause) by the induction of AxiomMath's proof of 0GFI
(`AlgebraicGeometry.Space.exists_isGE_of_lowHomVanishingOnCompact`) over elementary distinguished
squares (Stacks 08GP), and their properties, from AxiomMath's.

## Main definitions

* `koszulSp hX l`: the Koszul object of a list `l` of global functions, AxiomMath's
  `AlgebraicGeometry.Space.koszul hX l` written out;
* `VanishesWhereUnitSp a M`: AxiomMath's `AlgebraicGeometry.Space.VanishesWhereUnit a M`
  written out;
* `unitLocusSieveSp hsq l U'`: AxiomMath's `AlgebraicGeometry.Space.unitLocusSieve hsq l U'`
  written out.

## Main results

* `koszulSp_eq_koszul`, `vanishesWhereUnitSp_eq`, `unitLocusSieveSp_eq`: the written-out
  definitions are AxiomMath's;
* `exists_pow_smul_eq_zero_of_koszulSp`: every morphism out of a Koszul object is killed by a
  power of each function of the list;
* `isZero_homology_of_hom_koszulSp_eq_zero`: graded Koszul detection;
* `qcohDerived_koszulSp`, `isCompactObject_koszulSp`: Koszul objects lie in `D_QCoh(𝒪_X)` and
  are compact there;
* `isZero_restrictSnd_koszulSp`: the Koszul object vanishes where the unit loci of its functions
  cover.

## Implementation notes

`koszulSp` is defined by the same recursion as AxiomMath's `koszul`, and `koszulSp hX l =
koszul hX l` holds by induction on `l`: `rfl` for `[]`, and for `a :: l` the induction hypothesis
under `(distinguished_cocone_triangle (a • 𝟙 _)).choose`.  AxiomMath's `structureModule Z` (an
`abbrev` for `SheafOfModules.unit _`) and `QcohDerived B S hS Y` (an `abbrev`, written
`qcohDerived Y` here) are written out by their bodies, as in
`FourierMukai/AlgebraicSpace/Supported/Basic.lean`.

The instance context is that of AxiomMath's `Spaces/Perfect/DetectingBoundedBelow.lean` and
`Spaces/Perfect/PerfectSupportedExtension.lean` (`SheafOfModules.instAbelian` at priority 5000,
`HasDerivedCategory.standard`, the sheafification instances of the small étale site), in which
AxiomMath's topos-level functors (`Rj_*`, `j_!`) and the site-level objects carry the same
instances.

## References

* GL26: Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces*,
  arXiv:2609.01298, Lemma A.9 (`lem:preferred_eq_class`).
* Stacks Project, Tags 08GP, 09IR, 0GFI.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
open AlgebraicGeometry AlgebraicGeometry.Space
open Stacks.Cohomology.DerivedPushforward (derivedPushforward)

namespace RelativeFM.Spaces.Supported

universe u

attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

attribute [local instance 5000] SheafOfModules.instAbelian

attribute [local instance] HasDerivedCategory.standard
  AlgebraicGeometry.Space.smallEtaleRingedSite_hasSheafify
  AlgebraicGeometry.Space.smallEtaleRingedSite_wEqualsLocallyBijective

attribute [local instance] smallEtaleRingedSite_hasSheafify_addCommGrpCat
  smallEtaleRingedSite_wEqualsLocallyBijective_addCommGrpCat

attribute [local instance] pointTopology

attribute [local instance] etaleModulePullback_additive preservesFiniteLimits_etaleModulePullback
  preservesFiniteColimits_etaleModulePullback

section Koszul

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {hX : IsAlgebraicSpace B S hS X}

/-- The rings of sections of the structure sheaf of the small étale site are commutative
(AxiomMath's instance `isMulCommutative_ringSheaf_smallEtale`, written out; a `Prop`). -/
instance isMulCommutative_ringSheaf_smallEtaleSp (U : (smallEtaleRingedSite B S hS X hX).Cᵒᵖ) :
    IsMulCommutative
      (((Stacks.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X hX).O)).obj.obj U) :=
  ⟨⟨fun a b => (chartRing_commRing B S hS X hX U.unop).mul_comm a b⟩⟩

/-- The ring of global functions on `X` (AxiomMath's local notation `globalRing hX`). -/
abbrev globalRingSp (hX : IsAlgebraicSpace B S hS X) :=
  Stacks.Cohomology.SiteModules.GlobalSectionRing
    (Stacks.SheafOfModules.Tensor.ringSheaf
      (AlgebraicGeometry.RingedSite.O (smallEtaleRingedSite _ _ _ _ hX)))

variable (hX) in
/-- **AxiomMath's Koszul object** `AlgebraicGeometry.Space.koszul hX l`, written out: `𝒪_X[0]` for
the empty list, and a cone of multiplication by `a` on the Koszul object of `l` for `a :: l`. -/
def koszulSp : List (globalRingSp hX) → DerivedCategory (Space.Modules.{u, u} B S hS X hX)
  | [] => (DerivedCategory.singleFunctor _ 0).obj (SheafOfModules.unit _)
  | a :: l => (distinguished_cocone_triangle (a • 𝟙 (koszulSp l))).choose

/-- The distinguished triangle `K(l) ⟶ K(l) ⟶ K(a :: l) ⟶ K(l)⟦1⟧` defining a Koszul object
(AxiomMath's `exists_distTriang_koszul_cons`, proved here from the definition). -/
theorem exists_distTriang_koszulSp_cons (a : globalRingSp hX) (l : List (globalRingSp hX)) :
    ∃ (g : koszulSp hX l ⟶ koszulSp hX (a :: l))
      (h : koszulSp hX (a :: l) ⟶ (koszulSp hX l)⟦(1 : ℤ)⟧),
      Triangle.mk (a • 𝟙 (koszulSp hX l)) g h ∈ distTriang _ :=
  (distinguished_cocone_triangle (a • 𝟙 (koszulSp hX l))).choose_spec

/-- **AxiomMath's `VanishesWhereUnit a M`**, written out: on every chart where `a` becomes a
unit, every cohomology sheaf of `M` has no nonzero section. -/
def VanishesWhereUnitSp (a : globalRingSp hX)
    (M : DerivedCategory (Space.Modules.{u, u} B S hS X hX)) : Prop :=
  ∀ (U : SmallEtale B S hS X), IsUnit (a.1 (op U)) → ∀ q : ℤ,
    Subsingleton (((DerivedCategory.homologyFunctor _ q).obj M).val.obj (op U))

end Koszul

section UnitLocus

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
variable {W : AlgebraicSpaces B S hS} {V : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
  {Uo : Subfunctor W.1} {fV : V ⟶ W.1}
  (hsq : IsElementaryDistinguishedSquare B S hS W.2 Uo fV)

/-- **AxiomMath's `unitLocusSieve hsq l U'`**, written out: the sieve on a chart `U'` of
`U ×_W V` of the charts over `U'` on which one of the global functions of `l` is a unit. -/
def unitLocusSieveSp (l : List (globalRingSp hsq.isAlgebraicSpace))
    (U' : SmallEtale B S hS (edsInter B S hS hsq).1) : Sieve U' where
  arrows Y _ := ∃ a ∈ l, IsUnit (a.1 (op ((smallEtalePostcomp B S hS (edsSnd B S hS hsq)
    (isEtale_edsSnd B S hS hsq)).obj Y)))
  downward_closed := by
    rintro Y Z - ⟨a, ha, hu⟩ g
    refine ⟨a, ha, ?_⟩
    have h := a.2 ((smallEtalePostcomp B S hS (edsSnd B S hS hsq) (isEtale_edsSnd B S hS hsq)).map
      g).op
    exact h ▸ hu.map (((Stacks.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS V
      hsq.isAlgebraicSpace).O)).obj.map ((smallEtalePostcomp B S hS (edsSnd B S hS hsq)
        (isEtale_edsSnd B S hS hsq)).map g).op).hom

end UnitLocus

/-- The category of `𝒪_X`-modules in AxiomMath's two spellings is the same (`rfl`). -/
theorem modules_eq_ringedToposModules {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    (X : AlgebraicSpaces B S hS) :
    SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X) =
      Space.Modules.{u, u} B S hS X.1 X.2 := rfl

/-! ### The inputs -/

section Koszul

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hX : IsAlgebraicSpace B S hS X)

/-- The written-out Koszul object `koszulSp` is
AxiomMath's `AlgebraicGeometry.Space.koszul`: by induction on the list, `rfl` for `[]` (AxiomMath's
`structureModule ⟨X, hX⟩` is an `abbrev` for `SheafOfModules.unit _`) and, for `a :: l`, the
induction hypothesis under `(distinguished_cocone_triangle (a • 𝟙 _)).choose`. -/
theorem koszulSp_eq_koszul : ∀ l : List (globalRingSp hX), koszulSp hX l = koszul hX l
  | [] => rfl
  | a :: l => by
    rw [koszulSp, koszul]
    exact congrArg (a₁ := koszulSp hX l) (a₂ := koszul hX l)
      (fun K => (Pretriangulated.distinguished_cocone_triangle (a • 𝟙 K)).choose)
      (koszulSp_eq_koszul l)

variable {hX} in
/-- `VanishesWhereUnitSp` is AxiomMath's `VanishesWhereUnit` (`rfl`). -/
theorem vanishesWhereUnitSp_eq (a : globalRingSp hX) :
    VanishesWhereUnitSp a = VanishesWhereUnit a := rfl

end Koszul

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- `unitLocusSieveSp` is AxiomMath's `unitLocusSieve` (`rfl`). -/
theorem unitLocusSieveSp_eq {W : AlgebraicSpaces B S hS} {V : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {Uo : Subfunctor W.1} {fV : V ⟶ W.1} (hsq : IsElementaryDistinguishedSquare B S hS W.2 Uo fV)
    (l : List (globalRingSp hsq.isAlgebraicSpace))
    (U' : SmallEtale B S hS (edsInter B S hS hsq).1) :
    unitLocusSieveSp B S hS hsq l U' = unitLocusSieve B S hS hsq l U' := rfl

section KoszulProperties

/-- **Torsion** (the étale-site form of a step of Stacks 09IR): every morphism from a Koszul object
into an object of `D_QCoh(𝒪_X)` vanishing where `a` is a unit is killed by a power of `a`, when
the small étale site of `X` has a final affine chart.  From AxiomMath's
`AlgebraicGeometry.Space.exists_pow_smul_eq_zero_of_koszul`, with `koszulSp` identified with
AxiomMath's `koszul` (`koszulSp_eq_koszul`) (module docstring for the spellings). -/
theorem exists_pow_smul_eq_zero_of_koszulSp :
    ∀ (X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hX : IsAlgebraicSpace B S hS X)
      (T : SmallEtale B S hS X) (_hT : IsTerminal T) (_hTa : IsAffineChart B S hS X T)
      (a : globalRingSp hX) (l : List (globalRingSp hX))
      (M : DerivedCategory (Space.Modules.{u, u} B S hS X hX)),
      qcohDerived ⟨X, hX⟩ M → VanishesWhereUnitSp a M →
        ∀ x : koszulSp hX l ⟶ M, ∃ N : ℕ, a ^ N • x = 0 := by
  intro X hX T hT hTa a l M hM hloc
  rw [koszulSp_eq_koszul hX l]
  exact exists_pow_smul_eq_zero_of_koszul T hT hTa a l M hM hloc

/-- **Graded Koszul detection**: for `M` in `D_QCoh(𝒪_X)` (final affine chart), vanishing where
each member of `l` is a unit, with every `K(l) ⟶ M⟦n⟧` zero for `n` in a set `D` of degrees,
`H^q(M) = 0` for `q ∈ D`.  From AxiomMath's
`AlgebraicGeometry.Space.isZero_homology_of_hom_koszul_eq_zero`, with `koszulSp` identified with
AxiomMath's `koszul` (`koszulSp_eq_koszul`). -/
theorem isZero_homology_of_hom_koszulSp_eq_zero :
    ∀ (X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hX : IsAlgebraicSpace B S hS X)
      (T : SmallEtale B S hS X) (_hT : IsTerminal T) (_hTa : IsAffineChart B S hS X T)
      (D : ℤ → Prop) (l : List (globalRingSp hX))
      (M : DerivedCategory (Space.Modules.{u, u} B S hS X hX)),
      qcohDerived ⟨X, hX⟩ M → (∀ b ∈ l, VanishesWhereUnitSp b M) →
        (∀ n : ℤ, D n → ∀ x : koszulSp hX l ⟶ M⟦n⟧, x = 0) →
        ∀ q : ℤ, D q → IsZero ((DerivedCategory.homologyFunctor _ q).obj M) := by
  intro X hX T hT hTa D l M hM hloc horth
  rw [koszulSp_eq_koszul hX l] at horth
  exact isZero_homology_of_hom_koszul_eq_zero T hT hTa D l M hM hloc horth

/-- **Koszul objects have quasi-coherent cohomology.**  From AxiomMath's
`AlgebraicGeometry.Space.qcohDerived_koszul`, with `koszulSp` identified with AxiomMath's `koszul`
(`koszulSp_eq_koszul`). -/
theorem qcohDerived_koszulSp :
    ∀ (X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hX : IsAlgebraicSpace B S hS X)
      (l : List (globalRingSp hX)), qcohDerived ⟨X, hX⟩ (koszulSp hX l) := by
  intro X hX l
  rw [koszulSp_eq_koszul hX l]
  exact qcohDerived_koszul l

/-- **Koszul objects are compact in `D_QCoh(𝒪_X)`** (final affine chart).  From AxiomMath's
`AlgebraicGeometry.Space.isCompactObject_koszulQuasicoherent`, with `koszulSp` identified with
AxiomMath's `koszul` (`koszulSp_eq_koszul`), with `koszulQuasicoherent hX l = ⟨koszul hX l,
qcohDerived_koszul l⟩` written out and the proof of quasi-coherence quantified (a `Prop`; module
docstring). -/
theorem isCompactObject_koszulSp :
    ∀ (X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hX : IsAlgebraicSpace B S hS X)
      (T : SmallEtale B S hS X) (_hT : IsTerminal T) (_hTa : IsAffineChart B S hS X T)
      (l : List (globalRingSp hX)) (h : qcohDerived ⟨X, hX⟩ (koszulSp hX l)),
      IsCompactObject.{u} (⟨koszulSp hX l, h⟩ : Space.QuasicoherentDerivedCategory.{u, u} B S hS X
        hX) := by
  intro X hX T hT hTa l
  rw [koszulSp_eq_koszul hX l]
  intro _
  exact isCompactObject_koszulQuasicoherent T hT hTa l

/-- **The Koszul object of functions whose unit loci cover `U ×_W V` vanishes there.**
From AxiomMath's `AlgebraicGeometry.Space.isZero_restrictSnd_koszul`, with `koszulSp` identified
with AxiomMath's `koszul` (`koszulSp_eq_koszul`). -/
theorem isZero_restrictSnd_koszulSp :
    ∀ {W : AlgebraicSpaces B S hS} {V : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {Uo : Subfunctor W.1}
      {fV : V ⟶ W.1} (hsq : IsElementaryDistinguishedSquare B S hS W.2 Uo fV)
      (l : List (Stacks.Cohomology.SiteModules.GlobalSectionRing
        ((Stacks.SheafOfModules.Tensor.ringSheaf
          (smallEtaleRingedSite B S hS V hsq.isAlgebraicSpace).O))))
      (_hb : ∀ U' : SmallEtale B S hS (edsInter B S hS hsq).1,
        unitLocusSieveSp B S hS hsq l U' ∈ SmallEtale.topology B S hS (edsInter B S hS hsq).1 U'),
      IsZero ((etaleModulePullback.{u, u} B S hS (edsSnd B S hS hsq)
        (isEtale_edsSnd B S hS hsq)).mapDerivedCategory.obj (koszulSp hsq.isAlgebraicSpace l)) := by
  intro W V Uo fV hsq l hb
  rw [koszulSp_eq_koszul hsq.isAlgebraicSpace l]
  exact isZero_restrictSnd_koszul hsq l hb

end KoszulProperties

end RelativeFM.Spaces.Supported
