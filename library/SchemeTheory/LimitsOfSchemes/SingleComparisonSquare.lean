/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/TopDegreeBaseChange/SingleComparisonSquare.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.DerivedPullback.CompositionUnconditional
public import SchemeTheory.LimitsOfSchemes.DerivedPullbackTopDegree

/-!
# The pullback comparison of a single complex around a commutative square

For a commutative square of ringed spaces, the comparisons `Lf^*(M[-d]) ⟶ (f^*M)[-d]` along the two
composites agree up to the isomorphisms of the composites.

## Main definitions

* `DCAG.AlgebraicGeometry.TopDegreeBaseChange.modulePullbackSquareIso`: the isomorphism of the two
  composite inverse images.

## Main results

* `DCAG.AlgebraicGeometry.TopDegreeBaseChange.derivedToOrdinaryPullbackSingle_congrOf`: the
  comparison for equal morphisms.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Category AlgebraicGeometry
open RingedSpaceModuleAdjunction HomologicalComplex
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces
open DCAG.DerivedPullback.Composition (derivedPullbackCompIsoCanonical)

namespace DCAG.AlgebraicGeometry.TopDegreeBaseChange

open DerivedCategory

universe u

/-! ### Compositions around a square -/

namespace SingleComparison

/-- The composition of the comparisons around a square, in a category. -/
theorem squareChain {C : Type*} [Category C] {A B B₂ A₂ Y₀ T Z₀ Z R R₀ : C}
    (c1 : A ⟶ B) (t : B ⟶ B₂) (ci : B₂ ⟶ A₂) (ch : A₂ ⟶ B₂)
    (rS1 : A₂ ⟶ Y₀) (rS2 : Y₀ ⟶ T) (rX1 : A ⟶ Z₀) (rX2 : Z₀ ⟶ Z)
    (Da : B ⟶ R₀) (Db : B₂ ⟶ R) (sa : R₀ ⟶ Z) (sb : R ⟶ T) (m : R₀ ⟶ R) (n : Z ⟶ R₀)
    (s : Z ⟶ T)
    (hA : rS1 ≫ rS2 = ch ≫ Db ≫ sb)
    (hB : rX1 ≫ rX2 = c1 ≫ Da ≫ sa)
    (hcongr : t ≫ Db = Da ≫ m)
    (hs : s = n ≫ m ≫ sb)
    (hci : ci ≫ ch = 𝟙 B₂)
    (hsa : sa ≫ n = 𝟙 R₀) :
    (c1 ≫ t ≫ ci) ≫ rS1 ≫ rS2 = rX1 ≫ rX2 ≫ s := by
  calc (c1 ≫ t ≫ ci) ≫ rS1 ≫ rS2
      = c1 ≫ t ≫ (ci ≫ ch) ≫ Db ≫ sb := by rw [hA]; simp only [Category.assoc]
    _ = c1 ≫ (t ≫ Db) ≫ sb := by rw [hci]; simp only [Category.id_comp, Category.assoc]
    _ = c1 ≫ Da ≫ m ≫ sb := by rw [hcongr]; simp only [Category.assoc]
    _ = (c1 ≫ Da ≫ sa) ≫ n ≫ m ≫ sb := by
        simp only [Category.assoc]
        rw [← Category.assoc sa n, hsa, Category.id_comp]
    _ = rX1 ≫ rX2 ≫ s := by rw [← hB, hs]; simp only [Category.assoc]

/-- `squareChain` with the first two morphisms given as one. -/
theorem squareChainIso {C : Type*} [Category C] {A B₂ A₂ Y₀ T R₀ R R' Z S₃ : C}
    (d1 : A ⟶ B₂) (ci : B₂ ⟶ A₂) (ch : A₂ ⟶ B₂)
    (rS1 : A₂ ⟶ Y₀) (rS2 : Y₀ ⟶ T) (rX1 : A ⟶ Z) (rX2 : Z ⟶ S₃)
    (c1h : A ⟶ R₀) (Da : R₀ ⟶ R) (Db : B₂ ⟶ R') (sa : R ⟶ S₃) (sb : R' ⟶ T) (m : R ⟶ R')
    {n : S₃ ⟶ R} {s : S₃ ⟶ T}
    (hA : rS1 ≫ rS2 = ch ≫ Db ≫ sb)
    (hB : rX1 ≫ rX2 = c1h ≫ Da ≫ sa)
    (hd1 : d1 ≫ Db = c1h ≫ Da ≫ m)
    (hs : s = n ≫ m ≫ sb)
    (hci : ci ≫ ch = 𝟙 B₂)
    (hsa : sa ≫ n = 𝟙 R) :
    (d1 ≫ ci) ≫ rS1 ≫ rS2 = rX1 ≫ rX2 ≫ s := by
  simpa using squareChain (𝟙 A) d1 ci ch rS1 rS2 rX1 rX2 (c1h ≫ Da) Db sa sb m n s hA
    (by simpa using hB) (by simpa using hd1) hs hci hsa

end SingleComparison

/-! ### Transport along an equality of morphisms -/

section Congr

variable {X S : RingedSpace.{u, u}}

attribute [local instance] HasDerivedCategory.standard

/-- The comparisons for equal morphisms `a` and `b`, composed with an isomorphism of the derived
pullback along `a`, agree. -/
theorem derivedToOrdinaryPullbackSingle_congrIso {a b : X ⟶ S} (h : a = b)
    {K : DerivedCategory (SheafOfModules.{u} (structureSheafRing S)) ⥤
      DerivedCategory (SheafOfModules.{u} (structureSheafRing X))}
    (c : K ≅ derivedPullback a)
    (M : SheafOfModules.{u} (structureSheafRing S)) (d : ℤ) :
    (c ≪≫ eqToIso (congrArg (fun k : X ⟶ S ↦ derivedPullback k) h)).hom.app
          ((singleFunctor (SheafOfModules.{u} (structureSheafRing S)) d).obj M) ≫
        derivedToOrdinaryPullbackSingle b M d =
      c.hom.app ((singleFunctor (SheafOfModules.{u} (structureSheafRing S)) d).obj M) ≫
        derivedToOrdinaryPullbackSingle a M d ≫
          (singleFunctor (SheafOfModules.{u} (structureSheafRing X)) d).map
            ((eqToHom (congrArg (fun k : X ⟶ S ↦ modulePullback k) h)).app M) := by
  subst h
  simp

/-- `derivedToOrdinaryPullbackSingle_congrIso` for an isomorphism equal to the transport along the
equality. -/
theorem derivedToOrdinaryPullbackSingle_congrOf {a b : X ⟶ S} (h : a = b)
    {K : DerivedCategory (SheafOfModules.{u} (structureSheafRing S)) ⥤
      DerivedCategory (SheafOfModules.{u} (structureSheafRing X))}
    (c : K ≅ derivedPullback a) (e : K ≅ derivedPullback b)
    (he : e = c ≪≫ eqToIso (congrArg (fun k : X ⟶ S ↦ derivedPullback k) h))
    (M : SheafOfModules.{u} (structureSheafRing S)) (d : ℤ) :
    e.hom.app ((singleFunctor (SheafOfModules.{u} (structureSheafRing S)) d).obj M) ≫
        derivedToOrdinaryPullbackSingle b M d =
      c.hom.app ((singleFunctor (SheafOfModules.{u} (structureSheafRing S)) d).obj M) ≫
        derivedToOrdinaryPullbackSingle a M d ≫
          (singleFunctor (SheafOfModules.{u} (structureSheafRing X)) d).map
            ((eqToHom (congrArg (fun k : X ⟶ S ↦ modulePullback k) h)).app M) := by
  subst he
  exact derivedToOrdinaryPullbackSingle_congrIso h c M d

end Congr

/-! ### The identification of the two composite inverse images -/

section Square

variable {X' X S' S : RingedSpace.{u, u}} (g' : X' ⟶ X) (f' : X' ⟶ S') (f : X ⟶ S) (g : S' ⟶ S)

/-- The isomorphism `f^* ⋙ g'^* ≅ g^* ⋙ f'^*` of the two composite inverse images around a
commutative square of ringed spaces. -/
def modulePullbackSquareIso (w : g' ≫ f = f' ≫ g) :
    modulePullback f ⋙ modulePullback g' ≅ modulePullback g ⋙ modulePullback f' :=
  DCAG.DerivedPullback.Composition.modulePullbackComp g' f ≪≫
    eqToIso (congrArg (fun k : X' ⟶ S ↦ modulePullback k) w) ≪≫
    (DCAG.DerivedPullback.Composition.modulePullbackComp f' g).symm

end Square

end DCAG.AlgebraicGeometry.TopDegreeBaseChange
