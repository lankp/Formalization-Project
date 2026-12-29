/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/EtaleNeighbourhood/Refinement.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.AlgebraicGeometry.Stalk
public import SchemeTheory.MoreOnMorphisms.Flatness.EtaleNeighborhood
public import Preliminaries.Tags.StacksAttribute

/-!
# Étale neighbourhoods are almost cofiltered

Two étale neighbourhoods of a point admit a common refinement, and two morphisms of étale
neighbourhoods which induce the same map on residue fields become equal after passing to a
further refinement. The category of étale neighbourhoods of `(S, s)` is therefore cofiltered up
to the residue field data, which is what makes the colimit computations of Tag 05KS possible.

## Main results

* `AlgebraicGeometry.fromSpecResidueField_comp_eq`: two morphisms of neighbourhoods inducing the
  same residue field map already agree on the spectrum of that residue field.

## Implementation notes

The first declaration states part (1) of the source lemma and the second states part (2). The
residue field maps in part (2) are transported along the given equalities of the images of the
distinguished point before they are compared.

The common refinement of part (1) is the fibre product of the two structure morphisms. For part
(2) one forms the morphism `U.scheme ⟶ V.scheme ×_S V.scheme` determined by the two morphisms
and pulls back the diagonal of `V.toBase` along it: the hypothesis on residue fields says
exactly that the distinguished point of `U` lands in the diagonal, so the pullback is again a
neighbourhood, and on it the two morphisms agree.

## References

* [Stacks Project, Tag 057A](https://stacks.math.columbia.edu/tag/057A)
-/

@[expose] public noncomputable section

open CategoryTheory

universe u

namespace AlgebraicGeometry

section Equalizer

variable {S : Scheme.{u}} {s : S} {U V : EtaleNeighborhood S s}

/-- The map `Spec κ(U.point) ⟶ U.scheme` sends the closed point to the distinguished point. -/
private lemma fromSpecResidueField_closedPoint_eq (U : EtaleNeighborhood S s) :
    U.scheme.fromSpecResidueField U.point
        (IsLocalRing.closedPoint (U.scheme.residueField U.point)) = U.point :=
  Scheme.fromSpecResidueField_apply U.point _

/-- Two morphisms of étale neighbourhoods which agree on residue fields agree after
restriction to the spectrum of the residue field at the distinguished point: a morphism out of
the spectrum of a field is determined by its image point together with the induced map of
residue fields. -/
theorem fromSpecResidueField_comp_eq (f g : U ⟶ V)
    (hκ : (V.scheme.residueFieldCongr f.map_point).inv ≫
        f.hom.residueFieldMap U.point =
      (V.scheme.residueFieldCongr g.map_point).inv ≫
        g.hom.residueFieldMap U.point) :
    U.scheme.fromSpecResidueField U.point ≫ f.hom =
      U.scheme.fromSpecResidueField U.point ≫ g.hom := by
  let i : Spec (.of (↑(U.scheme.residueField U.point))) ⟶ U.scheme :=
    U.scheme.fromSpecResidueField U.point
  have hepoint : i (IsLocalRing.closedPoint (U.scheme.residueField U.point)) = U.point :=
    fromSpecResidueField_closedPoint_eq U
  have he : f.hom (i (IsLocalRing.closedPoint (U.scheme.residueField U.point))) =
      g.hom (i (IsLocalRing.closedPoint (U.scheme.residueField U.point))) := by
    simpa only [hepoint] using f.map_point.trans g.map_point.symm
  let d : U.scheme.residueField
      (i (IsLocalRing.closedPoint (U.scheme.residueField U.point))) ⟶
      U.scheme.residueField U.point :=
    @Scheme.descResidueField (↑(U.scheme.residueField U.point)) inferInstance
      U.scheme (i (IsLocalRing.closedPoint (U.scheme.residueField U.point)))
      (Scheme.stalkClosedPointTo i)
      (Scheme.isLocalHom_stalkClosedPointTo' i)
  have hdesc : d = (U.scheme.residueFieldCongr hepoint).hom := by
    rw [← Spec.map_inj, ← cancel_mono (U.scheme.fromSpecResidueField
      (i (IsLocalRing.closedPoint (U.scheme.residueField U.point))))]
    exact (Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField
      (U.scheme.residueField U.point) U.scheme i).trans
      (Scheme.residueFieldCongr_fromSpecResidueField hepoint).symm
  have : IsLocalHom (Scheme.stalkClosedPointTo (i ≫ f.hom)).hom :=
    Scheme.isLocalHom_stalkClosedPointTo' (i ≫ f.hom)
  have : IsLocalHom (Scheme.stalkClosedPointTo (i ≫ g.hom)).hom :=
    Scheme.isLocalHom_stalkClosedPointTo' (i ≫ g.hom)
  apply (Scheme.SpecToEquivOfField (U.scheme.residueField U.point) V.scheme).injective
  rw [Scheme.SpecToEquivOfField_eq_iff]
  refine ⟨?_, ?_⟩
  · exact he
  · have hmain : Scheme.Hom.residueFieldMap f.hom
        (i (IsLocalRing.closedPoint (U.scheme.residueField U.point))) ≫ d =
        (V.scheme.residueFieldCongr he).hom ≫
          Scheme.Hom.residueFieldMap g.hom
            (i (IsLocalRing.closedPoint (U.scheme.residueField U.point))) ≫ d := by
      rw [hdesc, Scheme.Hom.residueFieldMap_congr' hepoint,
        Scheme.Hom.residueFieldMap_congr' hepoint]
      have hκ'' := congrArg ((V.scheme.residueFieldCongr (congrArg f.hom hepoint)).hom ≫ ·)
        (congrArg ((V.scheme.residueFieldCongr f.map_point).hom ≫ ·) hκ)
      simpa [Scheme.residueFieldCongr_trans_hom, ← Category.assoc, he] using hκ''
    simp only [Scheme.SpecToEquivOfField_apply_snd]
    exact (Scheme.descResidueField_stalkClosedPointTo_comp
      (K := ↑(U.scheme.residueField U.point)) (f := f.hom) i).trans (hmain.trans
      (congrArg ((V.scheme.residueFieldCongr he).hom ≫ ·)
        (Scheme.descResidueField_stalkClosedPointTo_comp
          (K := ↑(U.scheme.residueField U.point)) (f := g.hom) i).symm))

end Equalizer

end AlgebraicGeometry
