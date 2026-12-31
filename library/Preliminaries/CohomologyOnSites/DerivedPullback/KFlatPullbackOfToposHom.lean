/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedPullback/KFlatPullbackOfToposHom.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; docstrings.
-/
module

public import Mathlib.CategoryTheory.Abelian.Pseudoelements
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.PullbackPushforwardAdjunction
public import Preliminaries.CohomologyOnSites.DerivedPullback.PullbackOfComplexes
public import Preliminaries.CohomologyOnSites.DerivedPushforward.AdjunctionForRingedTopoi
public import Preliminaries.CohomologyOnSites.DerivedTensor.FlatTransport
public import Preliminaries.CohomologyOnSites.KFlat.FlatCycles
public import Preliminaries.CohomologyOnSites.KFlat.KernelOfResolution
public import Preliminaries.CohomologyOnSites.KFlat.ResolutionsOnARingedSite
public import Preliminaries.CohomologyOnSites.KFlat.TwoOutOfThreeShortExact
public import Preliminaries.ModulesOnSites.Sheaf.FlatCriterion
public import Preliminaries.ModulesOnSites.Sheaf.PullbackShortExactFlat
public import Preliminaries.ModulesOnSites.Sheaf.PushforwardExact
public import Preliminaries.ModulesOnSites.Sites.Cohomology.DerivedPushforward.PullbackAdjunction
public import Preliminaries.MoreOnAlgebra.KFlat.BifunctorBoundedAbove
public import Preliminaries.MoreOnAlgebra.KFlat.Flat
import Preliminaries.Tags.StacksAttribute

/-!
# The pull-back preserves K-flat complexes of flat modules

Let `f : X ⟶ Y` be a morphism of ringed topoi and `K` a K-flat complex of flat `O_Y`-modules. Then
`f^* K` is a K-flat complex of flat modules.

## Main definitions

* `DCAG.Sheaves.DerivedPullback.KFlatPullbackOfToposHom.pullbackComplex`: the functor `f^*` on
  complexes.

## Main results

* `DCAG.Sheaves.DerivedPullback.KFlatPullbackOfToposHom.kFlat_pullbackComplex`
* `DCAG.Sheaves.DerivedPullback.KFlatPullbackOfToposHom.isKFlat_pullbackMapHomotopy`

## References

* [Stacks Project, Tag 0G7E](https://stacks.math.columbia.edu/tag/0G7E)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.RingedToposHom
open DCAG.SheafOfModules.KFlatResolution
    (isFlat_truncLE_X kernelSequence_shortExact_flat_kFlat_acyclic)
open DCAG.SheafOfModules.Tensor (ringSheaf)

universe v u w v' u' w'

namespace DCAG.Sheaves.DerivedPullback.KFlatPullbackOfToposHom

variable {X : RingedTopos.{v, u, w}} {Y : RingedTopos.{v', u', w'}}
  [X.J.HasSheafCompose (forget RingCat.{w})] [Y.J.HasSheafCompose (forget RingCat.{w'})]
  [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{w'} RingCat.{w'})]
  [X.J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [Y.J.HasSheafCompose (forget AddCommGrpCat.{w'})]
  [HasSheafify X.J AddCommGrpCat.{w}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasSheafify Y.J AddCommGrpCat.{w'}] [Y.J.WEqualsLocallyBijective AddCommGrpCat.{w'}]
  [HasSheafify X.J (Type w)] [HasSheafify Y.J (Type w')]

/-- The functor `f^*` on complexes of modules, term by term. -/
abbrev pullbackComplex (f : RingedToposHom X Y) :
    CochainComplex (SheafOfModules.{w'} (ringSheaf Y.O)) ℤ ⥤
      CochainComplex (SheafOfModules.{w} (ringSheaf X.O)) ℤ :=
  (f.toModulesHom.pullbackModules).mapHomologicalComplex (ComplexShape.up ℤ)

/-! ### Flat terms and exactness -/

/-- The terms of `f^* K` are flat if those of `K` are. -/
theorem isFlat_pullbackComplex_X (f : RingedToposHom X Y)
    (K : CochainComplex (SheafOfModules.{w'} (ringSheaf Y.O)) ℤ)
    (hflatK : ∀ i : ℤ, AlgebraicGeometry.SheafOfModules.IsFlat.{v', u', w', w'} (O := Y.O) (K.X i))
    (i : ℤ) :
    AlgebraicGeometry.SheafOfModules.IsFlat.{v, u, w, w} (O := X.O)
      (((pullbackComplex f).obj K).X i) :=
  DCAG.Sheaves.RingedToposModules.isFlat_pullbackModules f.toModulesHom _ (hflatK i)

/-! ### The pull-back of a colimit of bounded above flat complexes -/

omit [HasSheafify X.J (Type w)] [HasSheafify Y.J (Type w')]
  [HasSheafify Y.J AddCommGrpCat.{w'}] [Y.J.WEqualsLocallyBijective AddCommGrpCat.{w'}] in
/-- If `L` has no terms above `b`, then neither has `f^* L`. -/
lemma isStrictlyLE_pullbackComplex (f : RingedToposHom X Y)
    (L : CochainComplex (SheafOfModules.{w'} (ringSheaf Y.O)) ℤ) (b : ℤ)
    [L.IsStrictlyLE b] : ((pullbackComplex f).obj L).IsStrictlyLE b := by
  rw [CochainComplex.isStrictlyLE_iff]
  intro i hi
  exact Functor.map_isZero (f.toModulesHom.pullbackModules) (L.isZero_of_isStrictlyLE b i hi)

/-- Let `L` be a bounded above complex of flat modules. Then `f^* L` is K-flat. -/
theorem kFlat_pullbackComplex_of_isStrictlyLE (f : RingedToposHom X Y)
    (L : CochainComplex (SheafOfModules.{w'} (ringSheaf Y.O)) ℤ) (b : ℤ)
    [L.IsStrictlyLE b]
    (hflat : ∀ i : ℤ, AlgebraicGeometry.SheafOfModules.IsFlat.{v', u', w', w'} (O := Y.O) (L.X i)) :
    DCAG.SheafOfModules.KFlat X.O ((pullbackComplex f).obj L) := by
  exact DCAG.SheafOfModules.kFlat_of_boundedAbove_of_flat X.O _
    ⟨b, isStrictlyLE_pullbackComplex f L b⟩ (isFlat_pullbackComplex_X f L hflat)

/-- Let `K` be the colimit of a sequence of bounded above complexes of flat modules. Then `f^* K` is
K-flat. -/
theorem kFlat_pullbackComplex_of_isColimit (f : RingedToposHom X Y)
    (D : ℕ ⥤ CochainComplex (SheafOfModules.{w'} (ringSheaf Y.O)) ℤ)
    (c : Cocone D) (hc : IsColimit c)
    (hLE : ∀ n : ℕ, ∃ b : ℤ, (D.obj n).IsStrictlyLE b)
    (hflat : ∀ (n : ℕ) (i : ℤ), AlgebraicGeometry.SheafOfModules.IsFlat.{v', u', w', w'}
      (O := Y.O) ((D.obj n).X i)) :
    DCAG.SheafOfModules.KFlat X.O ((pullbackComplex f).obj c.pt) := by
  have : PreservesColimitsOfSize.{0, 0} (f.toModulesHom.pullbackModules) :=
    (pullbackAdjPushforwardModules f).leftAdjoint_preservesColimits
  have hp := CochainComplex.KFlat.preservesColimit_mapHomologicalComplex D
    f.toModulesHom.pullbackModules
  have := DCAG.SheafOfModules.KFlatResolution.hasTotal X.O
  refine CochainComplex.KFlatBifunctor.kFlat_of_isColimit _
    ((pullbackComplex f).mapCocone c) (isColimitOfPreserves (pullbackComplex f) hc)
    (DCAG.SheafOfModules.KFlatResolution.preservesColimitsOfShape_nat_sheafTensor_obj X.O)
      (DCAG.SheafOfModules.KFlatResolution.acyclic_of_isColimit_nat X.O) fun n ↦ ?_
  obtain ⟨b, hb⟩ := hLE n
  exact kFlat_pullbackComplex_of_isStrictlyLE f (D.obj n) b (hflat n)

/-- Let `M` be a complex with flat terms and flat cycles. Then `f^* M` is K-flat, because `M` is the
colimit of its truncations. -/
theorem kFlat_pullbackComplex_of_isFlat_cycles (f : RingedToposHom X Y)
    (M : CochainComplex (SheafOfModules.{w'} (ringSheaf Y.O)) ℤ)
    (hflat : ∀ i : ℤ, AlgebraicGeometry.SheafOfModules.IsFlat.{v', u', w', w'} (O := Y.O) (M.X i))
    (hcyc : ∀ n : ℤ, AlgebraicGeometry.SheafOfModules.IsFlat.{v', u', w', w'} (O := Y.O)
      (M.cycles n)) :
    DCAG.SheafOfModules.KFlat X.O ((pullbackComplex f).obj M) :=
  kFlat_pullbackComplex_of_isColimit f
    (CochainComplex.KFlat.truncLESequence M) (CochainComplex.KFlat.truncLECocone M)
    (CochainComplex.KFlat.isColimitTruncLECocone M)
    (fun n ↦ ⟨(n : ℤ), inferInstanceAs ((M.truncLE (n : ℤ)).IsStrictlyLE (n : ℤ))⟩)
    (fun n i ↦ isFlat_truncLE_X Y.O M hflat hcyc (n : ℤ) i)

/-- Let `M` be an acyclic K-flat complex of flat modules. Then `f^* M` is K-flat. -/
theorem kFlat_pullbackComplex_of_acyclic (f : RingedToposHom X Y)
    (M : CochainComplex (SheafOfModules.{w'} (ringSheaf Y.O)) ℤ)
    (hacyc : M.Acyclic) (hM : DCAG.SheafOfModules.KFlat Y.O M)
    (hflat : ∀ i : ℤ, AlgebraicGeometry.SheafOfModules.IsFlat.{v', u', w', w'} (O := Y.O) (M.X i)) :
    DCAG.SheafOfModules.KFlat X.O ((pullbackComplex f).obj M) :=
  kFlat_pullbackComplex_of_isFlat_cycles f M hflat
    (DCAG.SheafOfModules.KFlatCycles.isFlat_cycles_of_kFlat_of_acyclic hM hacyc hflat)

/-! ### The pull-back of a K-flat complex -/

/-- The pull-back of a short exact sequence of complexes whose last complex has flat terms is exact.
-/
theorem shortExact_map_pullbackComplex (f : RingedToposHom X Y)
    (S : ShortComplex
      (CochainComplex (SheafOfModules.{w'} (ringSheaf Y.O)) ℤ))
    (hS : S.ShortExact)
    (hflat : ∀ i : ℤ, AlgebraicGeometry.SheafOfModules.IsFlat.{v', u', w', w'} (O := Y.O)
      (S.X₃.X i)) :
    (S.map (pullbackComplex f)).ShortExact := by
  refine HomologicalComplex.shortExact_of_degreewise_shortExact _ fun i ↦ ?_
  exact DCAG.Sheaves.RingedToposModules.shortExact_map_pullbackModules f.toModulesHom
      (S.map (HomologicalComplex.eval _ (ComplexShape.up ℤ) i))
    (hS.map_of_exact (HomologicalComplex.eval _ (ComplexShape.up ℤ) i)) (hflat i)

/-- Let `0 ⟶ K₁ ⟶ K₂ ⟶ K₃ ⟶ 0` be exact and let `K₃` have flat terms. If `f^* K₁` and `f^* K₂` are
K-flat, then so is `f^* K₃`. -/
theorem kFlat_pullbackComplex_of_shortExact (f : RingedToposHom X Y)
    (S : ShortComplex
      (CochainComplex (SheafOfModules.{w'} (ringSheaf Y.O)) ℤ))
    (hS : S.ShortExact)
    (hflat₃ : ∀ i : ℤ, AlgebraicGeometry.SheafOfModules.IsFlat.{v', u', w', w'} (O := Y.O)
      (S.X₃.X i))
    (h₁ : DCAG.SheafOfModules.KFlat X.O ((pullbackComplex f).obj S.X₁))
    (h₂ : DCAG.SheafOfModules.KFlat X.O ((pullbackComplex f).obj S.X₂)) :
    DCAG.SheafOfModules.KFlat X.O ((pullbackComplex f).obj S.X₃) :=
  DCAG.SheafOfModules.KFlatTwoOutOfThree.kFlat_right_of_shortExact X.O
    (S.map (pullbackComplex f)) (shortExact_map_pullbackComplex f S hS hflat₃)
    (isFlat_pullbackComplex_X f _ hflat₃) h₁ h₂

/-- Let `K` be a K-flat complex of flat modules. Then `f^* K` is K-flat. For there is a surjective
quasi-isomorphism `L ⟶ K`, where `L` is the colimit of a sequence of bounded above complexes of flat
modules. Its kernel is an acyclic K-flat complex of flat modules. -/
theorem kFlat_pullbackComplex (f : RingedToposHom X Y)
    (K : CochainComplex (SheafOfModules.{w'} (ringSheaf Y.O)) ℤ)
    (hK : DCAG.SheafOfModules.KFlat Y.O K)
    (hflatK : ∀ i : ℤ, AlgebraicGeometry.SheafOfModules.IsFlat.{v', u', w', w'} (O := Y.O)
      (K.X i)) :
    DCAG.SheafOfModules.KFlat X.O ((pullbackComplex f).obj K) := by
  obtain ⟨D, α, hLE, hDflat, hqis, hepi⟩ :=
    DCAG.SheafOfModules.KFlatResolution.exists_resolution_colimit Y.O K
  obtain ⟨hS, hMflat, hMkflat, hMacyc⟩ :=
    kernelSequence_shortExact_flat_kFlat_acyclic Y.O hK hflatK
      (DCAG.SheafOfModules.KFlatResolution.isFlat_colimit_X Y.O D hDflat)
      (DCAG.SheafOfModules.KFlatResolution.kFlat_colimit_of_isStrictlyLE_of_isFlat Y.O D
        hLE hDflat) α hqis (HomologicalComplex.epi_of_epi_f α hepi)
  exact kFlat_pullbackComplex_of_shortExact f (ShortComplex.kernelSequence α) hS hflatK
    (kFlat_pullbackComplex_of_acyclic f _ hMacyc hMkflat hMflat)
    (kFlat_pullbackComplex_of_isColimit f D (colimit.cocone D) (colimit.isColimit D) hLE hDflat)

/-! ### The homotopy category -/

/-- **Tag 0G7E.** The functor `f^*` on the homotopy category preserves K-flat complexes of flat
modules. -/
@[stacks 0G7E "K-flat with flat terms is preserved, for an arbitrary morphism of ringed topoi"]
theorem isKFlat_pullbackMapHomotopy (f : RingedToposHom X Y)
    (K : HomotopyCategory (SheafOfModules.{w'} (ringSheaf Y.O))
      (ComplexShape.up ℤ))
    (hK : DCAG.Cohomology.DerivedPullbackPushforwardAdjunction.IsKFlat (Y := Y) K) :
    DCAG.Cohomology.DerivedPullbackPushforwardAdjunction.IsKFlat (Y := X)
      ((DCAG.Cohomology.DerivedPushforward.pullbackMapHomotopy f).obj K) := by
  refine ⟨?_, fun i ↦ isFlat_pullbackComplex_X f K.as hK.2 i⟩
  exact (DCAG.SheafOfModules.KFlat.kFlat_iff_kFlatBifunctor X.O _).1
    (kFlat_pullbackComplex f K.as
      ((DCAG.SheafOfModules.KFlat.kFlat_iff_kFlatBifunctor Y.O K.as).2 hK.1) hK.2)

end DCAG.Sheaves.DerivedPullback.KFlatPullbackOfToposHom

end
