/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/Germs/EtaleFibreSupportDimension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Geometrically.Irreducible
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Preliminaries.SheavesOfModules.Divisors.AssociatedPoints.Support
public import Preliminaries.SheavesOfModules.FiniteType
public import Preliminaries.Topology.Sober.Defs
public import SchemeTheory.Descent.Germs.EtaleLocalDimension
public import SchemeTheory.MoreOnMorphisms.Basic
public import SchemeTheory.MoreOnMorphisms.NowhereDenseFibres.FibrePoints
public import SchemeTheory.MoreOnMorphisms.NowhereDenseFibres.Topology
public import SchemeTheory.MorphismsOfSchemes.Support.PullbackSkyscraper
public import SchemeTheory.Varieties.Defs.Dimension.NonemptyOpen

/-!
# Dimension of fibres and supports along an étale morphism

## Main results

* `AlgebraicGeometry.topologicalKrullDimAt_preimage_eq_of_etale`: the preimage of a closed subset
  `C` along an étale morphism `f` has at `x` the local dimension of `C` at `f x`.
* `AlgebraicGeometry.topologicalKrullDim_preimage_eq_of_etale`: it has the dimension of `C`, if `C`
  attains its dimension at the image of one of its points.
* `AlgebraicGeometry.topologicalKrullDim_fiber_comp_eq_of_etale`: for `u` étale, the fibres of
  `u ≫ g` and of `g` have the same dimension, if they are geometrically irreducible.
* `AlgebraicGeometry.exists_mem_supp_fiber_dimension_of_etale`: the dimension of the support of a
  module on a fibre, and the point at which it is attained, are preserved by an étale morphism.

## References

* [Stacks Project, Tag 04N4](https://stacks.math.columbia.edu/tag/04N4)
* [Stacks Project, Tag 0A21](https://stacks.math.columbia.edu/tag/0A21)
* [Stacks Project, Tag 056J](https://stacks.math.columbia.edu/tag/056J)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

/-! ### Preimages of closed subsets -/

/-- The preimage of a closed subset along an étale morphism has the same local dimension at a
point as the subset has at the image of that point. -/
theorem topologicalKrullDimAt_preimage_eq_of_etale {X Y : Scheme.{u}} (f : X ⟶ Y) [Etale f]
    (C : Set Y) (hC : IsClosed C) (x : f ⁻¹' C) :
    topologicalKrullDimAt (f ⁻¹' C) x = topologicalKrullDimAt C ⟨f x, x.property⟩ := by
  let r := C.restrictPreimage (f : X → Y)
  have hr : ∀ ⦃u v : f ⁻¹' C⦄, u ⤳ v → r u = r v → u = v := fun u v huv h ↦
    Subtype.ext ((f.isDiscrete_preimage_singleton (f u)).eq_of_specializes
      ((subtype_specializes_iff u v).mp huv) (by simp) (congrArg Subtype.val h).symm)
  have : QuasiSober C := hC.isClosedEmbedding_subtypeVal.quasiSober
  have : QuasiSober (f ⁻¹' C) := (hC.preimage f.continuous).isClosedEmbedding_subtypeVal.quasiSober
  exact Topology.topologicalKrullDimAt_eq_of_isOpenMap_of_generalizingMap r
    (f.continuous.restrictPreimage) (f.isOpenMap.restrictPreimage C)
    ((Flat.generalizingMap f).restrictPreimage C) hr x

/-- If the dimension of a closed subset is attained as a local dimension at the image of a point
of the preimage along an étale morphism, then the preimage has the same dimension, and attains it
at that point. -/
theorem topologicalKrullDim_preimage_eq_of_etale {X Y : Scheme.{u}} (f : X ⟶ Y) [Etale f]
    (C : Set Y) (hC : IsClosed C) (x : f ⁻¹' C)
    (hx : topologicalKrullDimAt C ⟨f x, x.property⟩ = topologicalKrullDim C) :
    topologicalKrullDim (f ⁻¹' C) = topologicalKrullDim C ∧
      topologicalKrullDimAt (f ⁻¹' C) x = topologicalKrullDim (f ⁻¹' C) := by
  have hlocal := (topologicalKrullDimAt_preimage_eq_of_etale f C hC x).trans hx
  have hdim : topologicalKrullDim (f ⁻¹' C) = topologicalKrullDim C := by
    refine le_antisymm ?_ ?_
    · rw [topologicalKrullDim_eq_iSup_topologicalKrullDimAt]
      refine iSup_le fun p ↦ ?_
      rw [topologicalKrullDimAt_preimage_eq_of_etale f C hC p]
      exact topologicalKrullDimAt_le_topologicalKrullDim _
    · rw [← hlocal]
      exact topologicalKrullDimAt_le_topologicalKrullDim _
  exact ⟨hdim, hlocal.trans hdim.symm⟩

/-! ### Fibres of a composition with an étale morphism -/

/-- The fibre of `u ≫ g` over a point is the base change of `u` along the inclusion of the fibre
of `g` over that point, with `AlgebraicGeometry.Scheme.Hom.fiberMapComp` as the projection. -/
theorem isPullback_fiberMapComp {X Y S : Scheme.{u}} (u : X ⟶ Y) (g : Y ⟶ S) (s : S) :
    IsPullback ((u ≫ g).fiberι s) (Scheme.Hom.fiberMapComp u g s) u (g.fiberι s) := by
  refine IsPullback.of_iso_pullback ⟨(Scheme.Hom.fiberMapComp_fiberι u g s).symm⟩
    (pullbackRightPullbackFstIso g (S.fromSpecResidueField s) u).symm ?_ rfl
  change (pullbackRightPullbackFstIso g (S.fromSpecResidueField s) u).inv ≫
    pullback.fst u (pullback.fst g (S.fromSpecResidueField s)) =
      pullback.fst (u ≫ g) (S.fromSpecResidueField s)
  exact pullbackRightPullbackFstIso_inv_fst _ _ _

/-- The comparison morphism from the fibre of `u ≫ g` to the fibre of `g` is étale when `u`
is. -/
instance etale_fiberMapComp {X Y S : Scheme.{u}} (u : X ⟶ Y) (g : Y ⟶ S) (s : S) [Etale u] :
    Etale (Scheme.Hom.fiberMapComp u g s) :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (self := Etale.etale_isStableUnderBaseChange) (isPullback_fiberMapComp u g s) ‹Etale u›

/-- The comparison morphism of fibres carries the canonical point of the fibre of `u ≫ g`
through a point of the source to the canonical point of the fibre of `g`. -/
private lemma fiberMapComp_asFiber {X Y S : Scheme.{u}} (u : X ⟶ Y) (g : Y ⟶ S) (x : X) :
    Scheme.Hom.fiberMapComp u g (g (u x)) ((u ≫ g).asFiber x) = g.asFiber (u x) :=
  Scheme.Hom.fiberMapComp_asFiberAt u g x (g (u x)) rfl

/-- For an étale `u` over `g`, with both composites having geometrically irreducible fibres, the
fibres of `u ≫ g` and of `g` over a point have the same dimension. -/
theorem topologicalKrullDim_fiber_comp_eq_of_etale {X Y S : Scheme.{u}} (u : X ⟶ Y) (g : Y ⟶ S)
    [Etale u] [LocallyOfFiniteType g] [GeometricallyIrreducible g]
    [GeometricallyIrreducible (u ≫ g)] (s : S) :
    topologicalKrullDim ((u ≫ g).fiber s) = topologicalKrullDim (g.fiber s) := by
  let a := Scheme.Hom.fiberMapComp u g s
  let x : (u ≫ g).fiber s := Classical.choice inferInstance
  have : LocallyOfFiniteType (g.fiberToSpecResidueField s) := by
    change LocallyOfFiniteType (pullback.snd g (S.fromSpecResidueField s))
    infer_instance
  have : LocallyOfFiniteType ((u ≫ g).fiberToSpecResidueField s) := by
    change LocallyOfFiniteType (pullback.snd (u ≫ g) (S.fromSpecResidueField s))
    infer_instance
  rw [topologicalKrullDim_eq_topologicalKrullDimAt_of_irreducible (S.residueField s) _
      ((u ≫ g).fiberToSpecResidueField s) x,
    topologicalKrullDim_eq_topologicalKrullDimAt_of_irreducible (S.residueField s) _
      (g.fiberToSpecResidueField s) (a x)]
  exact topologicalKrullDimAt_eq_of_etale a x

/-! ### The support of a module on a fibre -/

/-- Let `u : X ⟶ Y` be étale over `g : Y ⟶ S`, let `F` on `Y` and `N` on `X` be of finite type
with the support of `N` the preimage of the support of `F`, and let `x : X`. If the support of
`F` on the fibre of `g` through `u x` has its dimension attained at `u x`, then the same holds
for `N` on the fibre of `u ≫ g` through `x`, and the two dimensions agree. -/
theorem exists_mem_supp_fiber_dimension_of_etale {X Y S : Scheme.{u}} (u : X ⟶ Y) (g : Y ⟶ S)
    [Etale u] (F : Y.Modules) (N : X.Modules) [F.IsFiniteType] [N.IsFiniteType]
    (hN : SheafOfModules.supp N = u ⁻¹' SheafOfModules.supp F) (x : X)
    (hx : g.asFiber (u x) ∈
      SheafOfModules.supp ((Scheme.Modules.pullback (g.fiberι (g (u x)))).obj F))
    (hd : topologicalKrullDimAt
        (SheafOfModules.supp ((Scheme.Modules.pullback (g.fiberι (g (u x)))).obj F))
        ⟨g.asFiber (u x), hx⟩ =
      topologicalKrullDim
        (SheafOfModules.supp ((Scheme.Modules.pullback (g.fiberι (g (u x)))).obj F))) :
    ∃ hx' : (u ≫ g).asFiber x ∈
      SheafOfModules.supp ((Scheme.Modules.pullback ((u ≫ g).fiberι ((u ≫ g) x))).obj N),
      topologicalKrullDim
          (SheafOfModules.supp ((Scheme.Modules.pullback ((u ≫ g).fiberι ((u ≫ g) x))).obj N)) =
        topologicalKrullDim
          (SheafOfModules.supp ((Scheme.Modules.pullback (g.fiberι (g (u x)))).obj F)) ∧
      topologicalKrullDimAt
          (SheafOfModules.supp ((Scheme.Modules.pullback ((u ≫ g).fiberι ((u ≫ g) x))).obj N))
          ⟨(u ≫ g).asFiber x, hx'⟩ =
        topologicalKrullDim
          (SheafOfModules.supp
            ((Scheme.Modules.pullback ((u ≫ g).fiberι ((u ≫ g) x))).obj N)) := by
  let a := Scheme.Hom.fiberMapComp u g (g (u x))
  let C := SheafOfModules.supp ((Scheme.Modules.pullback (g.fiberι (g (u x)))).obj F)
  have : ((Scheme.Modules.pullback (g.fiberι (g (u x)))).obj F).IsFiniteType :=
    SheafOfModules.pullback_isFiniteType (g.fiberι (g (u x))).toLRSHom.toShHom F
  have hs : SheafOfModules.supp
      ((Scheme.Modules.pullback ((u ≫ g).fiberι ((u ≫ g) x))).obj N) = a ⁻¹' C := by
    dsimp only [C]
    rw [DCAG.Modules.supp_pullback, DCAG.Modules.supp_pullback, hN]
    ext p
    change u ((u ≫ g).fiberι _ p) ∈ SheafOfModules.supp F ↔
      g.fiberι _ (a p) ∈ SheafOfModules.supp F
    have hh : g.fiberι (g (u x)) (a p) = u ((u ≫ g).fiberι (g (u x)) p) :=
      congrArg (fun k ↦ k p) (Scheme.Hom.fiberMapComp_fiberι u g (g (u x)))
    exact (congrArg (fun y ↦ y ∈ SheafOfModules.supp F) hh.symm).to_iff
  have hp : a ((u ≫ g).asFiber x) = g.asFiber (u x) := fiberMapComp_asFiber u g x
  have hx' : (u ≫ g).asFiber x ∈ a ⁻¹' C := by
    change a _ ∈ C
    rw [hp]
    exact hx
  have hd' : topologicalKrullDimAt C ⟨a ((u ≫ g).asFiber x), hx'⟩ = topologicalKrullDim C := by
    convert hd using 1
    exact congrArg _ (Subtype.ext hp)
  rw [hs]
  exact ⟨hx', topologicalKrullDim_preimage_eq_of_etale a C (SheafOfModules.isClosed_supp _)
    ⟨(u ≫ g).asFiber x, hx'⟩ hd'⟩

end AlgebraicGeometry

end
