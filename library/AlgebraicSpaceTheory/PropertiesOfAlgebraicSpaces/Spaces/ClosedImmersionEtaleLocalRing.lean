/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ClosedImmersionEtaleLocalRing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.Syntomic.Etale
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.Categories.FiberedInGroupoids.TwoCategory
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.FlatEtaleLocalRing
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionChartCoverDensity
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineEtaleDenseSubsite
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleStalkPullback
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.TorIndependenceEtaleLocal

/-!
# The étale local rings of a closed immersion

## Main results

* `AlgebraicGeometry.Space.exists_hom_of_isCoverDense`: every étale neighbourhood is refined by one
  whose chart lies in the image of a cover-dense functor.
* `AlgebraicGeometry.Space.surjective_snd_appTop_of_isClosedImmersion`: a closed immersion is
  surjective on the regular functions of an affine chart.
* `AlgebraicGeometry.Space.surjective_etaleLocalRingMap_of_isClosedImmersion`: the homomorphism of
  étale local rings of a closed immersion is surjective.

## References

* [Stacks Project, Tag 04KG](https://stacks.math.columbia.edu/tag/04KG)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v w

namespace AlgebraicGeometry.Space

/-- Every étale neighbourhood is refined by one whose chart lies in the image of a cover-dense
functor. -/
theorem exists_hom_of_isCoverDense {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {A : Type w} [Category.{v} A]
    (G : A ⥤ SmallEtale B S hS F) [G.IsCoverDense (SmallEtale.topology B S hS F)]
    (hF : IsAlgebraicSpace B S hS F) (x : GeometricPoint B S hS F)
    (N : SmallEtaleNeighborhood x) :
    ∃ (a : A) (p : GeometricFiber B S hS F x (G.obj a)) (g : G.obj a ⟶ N.chart),
      p.1 ≫ (SmallEtale.toOver B S hS F).map g = N.point := by
  obtain ⟨W, g, hg, q, hq⟩ := (etaleSitePoint B S hS F x hF).jointly_surjective _
    (G.is_cover_of_isCoverDense (SmallEtale.topology B S hS F) N.chart)
    ⟨N.point, N.point_comp⟩
  obtain ⟨⟨a, l, m, hfac⟩⟩ := hg
  refine ⟨a, (geometricFiber B S hS F x).map l q, m, ?_⟩
  rw [← hfac, Functor.map_comp_apply] at hq
  exact congrArg Subtype.val hq

/-- A closed immersion is surjective on the regular functions of an affine chart. -/
theorem surjective_snd_appTop_of_isClosedImmersion (B : BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)
    (hf : IsClosedImmersion B S hS f.hom) (V : SmallEtale B S hS Y.1)
    (hV : IsAffine ((BigFppfOver.toScheme B S hS).obj V.1.left)) :
    Function.Surjective
      ((BigFppfOver.toScheme B S hS).map (hf.rep.snd V.1.hom)).appTop := by
  have := hV
  have : AlgebraicGeometry.IsClosedImmersion
      ((BigFppfOver.toScheme B S hS).map (hf.rep.snd V.1.hom)) := hf.property_snd V.1.hom
  exact (AlgebraicGeometry.IsClosedImmersion.isAffine_surjective_of_isAffine
    ((BigFppfOver.toScheme B S hS).map (hf.rep.snd V.1.hom))).2

section Neighborhoods

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) {X Y : AlgebraicSpaces B S hS}

/-- Lifts of `x` to base changes of charts of `Y` are compatible with a morphism of charts if their
images are. -/
private theorem geometricFiber_map_smallBaseChange_map (f : X ⟶ Y)
    (hf : yoneda.relativelyRepresentable f.hom) (x : GeometricPoint B S hS X.1)
    {V W : SmallEtale B S hS Y.1} (k : V ⟶ W)
    (p : GeometricFiber B S hS X.1 x ((smallBaseChange B S hS f hf).obj V))
    (q : GeometricFiber B S hS X.1 x ((smallBaseChange B S hS f hf).obj W))
    (h : (geometricFiber B S hS Y.1 (geometricPointMap f.hom x)).map k
      ((smallBaseChangeFiberMap B S hS f hf x).app V p) =
        (smallBaseChangeFiberMap B S hS f hf x).app W q) :
    (geometricFiber B S hS X.1 x).map ((smallBaseChange B S hS f hf).map k) p = q :=
  (smallBaseChangeFiberMap_bijective B S hS f hf x W).1
    ((congrArg (fun φ ↦ φ p) ((smallBaseChangeFiberMap B S hS f hf x).naturality k)).trans h)

/-- For a closed immersion `X ⟶ Y`, every étale neighbourhood of `x` is refined by the base change
of an affine chart of `Y`. -/
private theorem exists_affine_smallBaseChange_hom (f : X ⟶ Y)
    (hf : IsClosedImmersion B S hS f.hom) (x : GeometricPoint B S hS X.1)
    (N : SmallEtaleNeighborhood x) :
    ∃ (V : SmallEtale B S hS Y.1)
      (p : GeometricFiber B S hS X.1 x ((smallBaseChange B S hS f hf.rep).obj V)),
      IsAffine ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS Y.1).obj V)) ∧
        Nonempty ((⟨(smallBaseChange B S hS f hf.rep).obj V, p.1, p.2⟩ :
          SmallEtaleNeighborhood x) ⟶ N) := by
  have := smallBaseChange_isCoverDense_of_isClosedImmersion B S hS f hf
  have := (AffineEtale.inclusion_isSpecialCocontinuous B S hS Y.1 Y.2).2.isCoverDense'
  obtain ⟨W, q, g, hg⟩ := exists_hom_of_isCoverDense (smallBaseChange B S hS f hf.rep) X.2 x N
  let q' := (smallBaseChangeFiberMap B S hS f hf.rep x).app W q
  obtain ⟨A, r, k, hk⟩ := exists_hom_of_isCoverDense (AffineEtale.inclusion B S hS Y.1) Y.2
    (geometricPointMap f.hom x) ⟨W, q'.1, q'.2⟩
  obtain ⟨p, hp⟩ := (smallBaseChangeFiberMap_bijective B S hS f hf.rep x
    ((AffineEtale.inclusion B S hS Y.1).obj A)).2 r
  have h := geometricFiber_map_smallBaseChange_map B S hS f hf.rep x k p q
    (by rw [hp]; exact Subtype.ext hk)
  refine ⟨_, p, AffineEtale.isAffine_toScheme B S hS Y.1 A,
    ⟨⟨(smallBaseChange B S hS f hf.rep).map k ≫ g, ?_⟩⟩⟩
  rw [Functor.map_comp, ← Category.assoc]
  exact Eq.trans (congrArg (fun z ↦ z ≫ (SmallEtale.toOver B S hS X.1).map g)
    (congrArg Subtype.val h)) hg

end Neighborhoods

/-- The homomorphism of étale local rings of a closed immersion is surjective. -/
theorem surjective_etaleLocalRingMap_of_isClosedImmersion (B : BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)
    (hf : IsClosedImmersion B S hS f.hom) (x : GeometricPoint B S hS X.1) :
    Function.Surjective (etaleLocalRingMap X.2 f.hom x) := by
  intro r
  obtain ⟨N, a, hNa⟩ := (spaceGerms_isColimit X.2).ι_jointly_surjective r
  obtain ⟨V, p, hV, ⟨m⟩⟩ := exists_affine_smallBaseChange_hom B S hS f hf x N.unop
  let q := (smallBaseChangeFiberMap B S hS f hf.rep x).app V p
  let V' : SmallEtaleNeighborhood (geometricPointMap f.hom x) := ⟨V, q.1, q.2⟩
  let U' : SmallEtaleNeighborhood x := ⟨(smallBaseChange B S hS f hf.rep).obj V, p.1, p.2⟩
  obtain ⟨b, hb⟩ := surjective_snd_appTop_of_isClosedImmersion B S hS f hf V hV
    ((Scheme.Γ.map ((BigFppfOver.toScheme B S hS).map
      ((SmallEtale.toOver B S hS X.1).map m.hom)).op).hom a)
  have hb' : (Scheme.Γ.map ((BigFppfOver.toScheme B S hS).map (hf.rep.snd V.1.hom)).op).hom b =
      (Scheme.Γ.map ((BigFppfOver.toScheme B S hS).map
        ((SmallEtale.toOver B S hS X.1).map m.hom)).op).hom a := by
    rw [Scheme.Γ_map_op]
    exact hb
  refine ⟨etaleLocalRingGerm B S hS Y.1 (geometricPointMap f.hom x) (Opposite.op V') b, ?_⟩
  have h := etaleLocalRingMap_isEtaleLocalRingMap X.2 f.hom x U' V' (hf.rep.snd V.1.hom)
    (hf.rep.w V.1.hom) rfl
  refine Eq.trans (congrArg (fun φ ↦ φ b) h).symm ?_
  change etaleLocalRingGerm B S hS X.1 x (Opposite.op U')
    ((Scheme.Γ.map ((BigFppfOver.toScheme B S hS).map (hf.rep.snd V.1.hom)).op).hom b) = r
  rw [hb']
  exact Eq.trans (congrArg (fun φ ↦ φ a)
    (etaleLocalRingGerm_comp_map (B := B) (S := S) (hS := hS) m)) hNa

end AlgebraicGeometry.Space

end
