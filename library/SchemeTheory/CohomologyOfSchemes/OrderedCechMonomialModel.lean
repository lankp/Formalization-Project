/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectiveSpace/Cohomology/OrderedCechMonomialModel.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.Cech.AlternatingCochainGroups
public import SchemeTheory.CohomologyOfSchemes.ChartSectionsComparison
public import SchemeTheory.CohomologyOfSchemes.OrderedChartIndexing
public import SchemeTheory.CohomologyOfSchemes.ProjectiveCohomology.ModelComparison

/-!
# The ordered Čech complex of a twisting sheaf in monomials

Let `R` be a ring and `ℙ = Proj R[T₀, …, Tₙ]`, covered by the standard opens `D₊(Tᵢ)`.

## Main definitions

* `DCAG.ProjectiveSpace.Cohomology.interChartAddEquiv`: the sections of `𝒪(d)` over the intersection
  of the opens of a tuple with distinct entries, by their coefficients.
* `DCAG.ProjectiveSpace.Cohomology.twistOrdCochainEquiv`: the isomorphism of the ordered Čech
  cochains of `𝒪(d)` with `laurentCechCochains`.

## Main results

* `DCAG.ProjectiveSpace.Cohomology.twistOrdCochainEquiv_ordD`: this isomorphism is compatible with
  the differentials.

## References

* [Stacks Project, Tag 01FG](https://stacks.math.columbia.edu/tag/01FG)
* [Stacks Project, Tag 01XT](https://stacks.math.columbia.edu/tag/01XT)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open DCAG.Cohomology.Basis (res res_id res_res)
open DCAG.Cohomology.CechSheaf (abSections)
open DCAG.ProjectiveCohomology (basicOpenXAtUniverse polyGrading)

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

namespace DCAG.ProjectiveSpace.Cohomology

/-! ### Chart intersections and chart denominators -/

/-- The tuple of indices of coordinates of a tuple of indices of the standard covering; reducible,
for rewriting with its values. -/
abbrev chartIndices {n p : ℕ} (x : Fin (p + 1) → ULift.{u} (Fin (n + 1))) :
    Fin (p + 1) → Fin (n + 1) := fun j => (x j).down

/-- For a tuple with distinct entries, `chartDenom` of the set of entries is the product of the
coordinates. -/
theorem chartDenom_image_univ (R : Type u) [CommRing R] (n p : ℕ)
    (f : Fin (p + 1) → Fin (n + 1)) (hf : Function.Injective f) :
    chartDenom R n (Finset.image f Finset.univ) = ∏ j, MvPolynomial.X (f j) := by
  rw [chartDenom, Finset.prod_image (fun a _ b _ h => hf h)]

/-- The intersection of the standard opens of a tuple with distinct entries is the standard open of
the product of the coordinates. -/
theorem inter_eq_basicOpen_chartDenom (R : Type u) [CommRing R] (n p : ℕ)
    (x : Fin (p + 1) → ULift.{u} (Fin (n + 1))) (hx : Function.Injective (chartIndices x)) :
    CechCochains.inter (X := TopCat.of (AlgebraicGeometry.Proj (polyGrading R n)))
        (basicOpenXAtUniverse R n) x
      = ProjectiveSpectrum.basicOpen (polyGrading R n)
          (chartDenom R n (Finset.image (chartIndices x) Finset.univ)) := by
  rw [chartDenom_image_univ R n p _ hx]
  exact DCAG.ProjectiveCohomology.iInf_projectiveSpectrum_basicOpen_X R (chartIndices x)

/-- The set of values of a tuple indexed by a nonempty type is nonempty. -/
theorem image_univ_nonempty {n p : ℕ} (f : Fin (p + 1) → Fin (n + 1)) :
    (Finset.image f Finset.univ).Nonempty :=
  ⟨f 0, Finset.mem_image.2 ⟨0, Finset.mem_univ 0, rfl⟩⟩

/-- Omitting a position of a tuple shrinks its set of values. -/
theorem image_univ_succAbove_subset {n p : ℕ} (f : Fin (p + 2) → Fin (n + 1))
    (j : Fin (p + 2)) :
    Finset.image (f ∘ j.succAbove) Finset.univ ⊆ Finset.image f Finset.univ := by
  intro a ha
  obtain ⟨k, -, hk⟩ := Finset.mem_image.1 ha
  exact Finset.mem_image.2 ⟨j.succAbove k, Finset.mem_univ _, hk⟩

/-- The tuple of indices of coordinates of a strictly increasing tuple is strictly increasing. -/
theorem strictMono_chartIndices {n p : ℕ} {x : Fin (p + 1) → ULift.{u} (Fin (n + 1))}
    (hx : StrictMono x) : StrictMono (chartIndices x) := fun _ _ h => hx h

/-! ### The Čech term at a tuple, as a monomial chart -/

/-- The isomorphism of the sections over two equal opens, by restriction. -/
def resAddEquivOfEq {X : Type u} [TopologicalSpace X]
    (Q : (Opens X)ᵒᵖ ⥤ AddCommGrpCat.{u}) {W W' : Opens X} (h : W = W') :
    ToType (Q.obj (op W)) ≃+ ToType (Q.obj (op W')) where
  toFun := res Q h.ge
  invFun := res Q h.le
  left_inv s := (res_res Q h.le h.ge s).trans (res_id Q s)
  right_inv s := (res_res Q h.ge h.le s).trans (res_id Q s)
  map_add' _ _ := map_add _ _ _

/-- The sections of `𝒪(d)` over the intersection of the standard opens of a tuple; reducible, for
the module structure. -/
abbrev twistInterSections (R : Type u) [CommRing R] (n : ℕ) (d : ℤ) {p : ℕ}
    (x : Fin (p + 1) → ULift.{u} (Fin (n + 1))) : Type u :=
  ToType ((abSections (ProjectiveSpectrum.Proj.twistingSheaf (polyGrading R n) d)).obj
    (op (CechCochains.inter (X := TopCat.of (AlgebraicGeometry.Proj (polyGrading R n)))
      (basicOpenXAtUniverse R n) x)))

/-- The isomorphism of the sections of `𝒪(d)` over the intersection of the standard opens of a tuple
with distinct entries with `twistChart`. -/
def interChartAddEquiv (R : Type u) [CommRing R] (n : ℕ) (d : ℤ) {p : ℕ}
    (x : Fin (p + 1) → ULift.{u} (Fin (n + 1))) (hx : Function.Injective (chartIndices x)) :
    twistInterSections R n d x ≃+ twistChart R n d (Set.range (chartIndices x)) :=
  (resAddEquivOfEq _ (inter_eq_basicOpen_chartDenom R n p x hx)).trans
    ((chartSectionsAddEquivTwistChart R n d (Finset.image (chartIndices x) Finset.univ)
        (image_univ_nonempty _)).trans
      (LinearEquiv.ofEq _ _ (congrArg (twistChart R n d)
        (coe_image_univ_eq_range (chartIndices x)))).toAddEquiv)

/-- The coefficients of a section under `interChartAddEquiv`. -/
theorem coe_interChartAddEquiv (R : Type u) [CommRing R] (n : ℕ) (d : ℤ) (p : ℕ)
    (x : Fin (p + 1) → ULift.{u} (Fin (n + 1))) (hx : Function.Injective (chartIndices x))
    (u : twistInterSections R n d x) :
    ((interChartAddEquiv R n d x hx u : twistChart R n d (Set.range (chartIndices x))) :
        (Fin (n + 1) → ℤ) →₀ R)
      = ((chartSectionsAddEquivTwistChart R n d (Finset.image (chartIndices x) Finset.univ)
            (image_univ_nonempty (chartIndices x))
            (res (abSections (ProjectiveSpectrum.Proj.twistingSheaf (polyGrading R n) d))
              (inter_eq_basicOpen_chartDenom R n p x hx).ge u) :
          twistChart R n d (↑(Finset.image (chartIndices x) Finset.univ) :
            Set (Fin (n + 1)))) : (Fin (n + 1) → ℤ) →₀ R) :=
  rfl

/-- The isomorphism `interChartAddEquiv` for a strictly increasing tuple of the standard covering.
-/
def ordInterChartAddEquiv (R : Type u) [CommRing R] (n : ℕ) (d : ℤ) (p : ℕ)
    (i : CechCochains.OrdIndex (I := ULift.{u} (Fin (n + 1))) p) :
    twistInterSections R n d i.1 ≃+ twistChart R n d (Set.range (chartIndices i.1)) :=
  interChartAddEquiv R n d i.1 (strictMono_chartIndices i.2).injective

/-- The intersection of the standard opens of a strictly increasing tuple is the standard open of
the product of the coordinates. -/
private theorem ord_inter_eq_basicOpen_chartDenom (R : Type u) [CommRing R] (n : ℕ) {p : ℕ}
    (i : CechCochains.OrdIndex (I := ULift.{u} (Fin (n + 1))) p) :
    CechCochains.inter (X := TopCat.of (AlgebraicGeometry.Proj (polyGrading R n)))
        (basicOpenXAtUniverse R n) i.1
      = ProjectiveSpectrum.basicOpen (polyGrading R n)
          (chartDenom R n (Finset.image (chartIndices i.1) Finset.univ)) :=
  inter_eq_basicOpen_chartDenom R n p i.1 (strictMono_chartIndices i.2).injective

/-- Restriction of a section of `𝒪(d)` to a smaller intersection does not change its coefficients.
-/
theorem coe_ordInterChartAddEquiv_restr (R : Type u) [CommRing R] (n : ℕ) (d : ℤ) {q r : ℕ}
    (k : CechCochains.OrdIndex (I := ULift.{u} (Fin (n + 1))) q)
    (l : CechCochains.OrdIndex (I := ULift.{u} (Fin (n + 1))) r)
    (hkl : Finset.image (chartIndices k.1) Finset.univ
      ⊆ Finset.image (chartIndices l.1) Finset.univ)
    (h : CechCochains.inter (X := TopCat.of (AlgebraicGeometry.Proj (polyGrading R n)))
          (basicOpenXAtUniverse R n) l.1
        ≤ CechCochains.inter (X := TopCat.of (AlgebraicGeometry.Proj (polyGrading R n)))
          (basicOpenXAtUniverse R n) k.1)
    (u : twistInterSections R n d k.1) :
    ((ordInterChartAddEquiv R n d r l
          (CechCochains.restr (X := TopCat.of (AlgebraicGeometry.Proj (polyGrading R n)))
            (abSections (ProjectiveSpectrum.Proj.twistingSheaf (polyGrading R n) d)) h u) :
        twistChart R n d (Set.range (chartIndices l.1))) : (Fin (n + 1) → ℤ) →₀ R)
      = ((ordInterChartAddEquiv R n d q k u :
          twistChart R n d (Set.range (chartIndices k.1))) : (Fin (n + 1) → ℤ) →₀ R) := by
  have hres :
      res (abSections (ProjectiveSpectrum.Proj.twistingSheaf (polyGrading R n) d))
          (ord_inter_eq_basicOpen_chartDenom R n l).ge
          (CechCochains.restr (X := TopCat.of (AlgebraicGeometry.Proj (polyGrading R n)))
            (abSections (ProjectiveSpectrum.Proj.twistingSheaf (polyGrading R n) d)) h u)
        = res (abSections (ProjectiveSpectrum.Proj.twistingSheaf (polyGrading R n) d))
            (basicOpen_chartDenom_le R n (Finset.image (chartIndices k.1) Finset.univ)
              (Finset.image (chartIndices l.1) Finset.univ) hkl)
            (res (abSections (ProjectiveSpectrum.Proj.twistingSheaf (polyGrading R n) d))
              (ord_inter_eq_basicOpen_chartDenom R n k).ge u) :=
    (res_res _ _ h u).trans (res_res _ _ _ u).symm
  refine (coe_interChartAddEquiv R n d r l.1 _ _).trans ?_
  refine Eq.trans ?_ (coe_interChartAddEquiv R n d q k.1 _ u).symm
  refine Eq.trans (congrArg Subtype.val
    ((congrArg (chartSectionsAddEquivTwistChart R n d
        (Finset.image (chartIndices l.1) Finset.univ)
        (image_univ_nonempty (chartIndices l.1))) hres).trans
      (chartSectionsAddEquivTwistChart_map_homOfLE R n d
        (Finset.image (chartIndices k.1) Finset.univ)
        (Finset.image (chartIndices l.1) Finset.univ)
        (image_univ_nonempty (chartIndices k.1)) hkl _))) ?_
  exact Submodule.coe_inclusion _ _

/-! ### The ordered Čech cochains, as the monomial cochains -/

/-- The strictly increasing tuple of the standard covering of a strictly increasing tuple of indices
of coordinates. -/
def ordIndexUp (n p : ℕ) (i : OrdTuple n p) :
    CechCochains.OrdIndex (I := ULift.{u} (Fin (n + 1))) p :=
  ⟨fun j => ULift.up (i.1 j), fun _ _ h => i.2 h⟩

/-- The strictly increasing tuple of indices of coordinates of a strictly increasing tuple of the
standard covering. -/
def ordIndexDown (n p : ℕ) (i : CechCochains.OrdIndex (I := ULift.{u} (Fin (n + 1))) p) :
    OrdTuple n p :=
  ⟨chartIndices i.1, strictMono_chartIndices i.2⟩

/-- The isomorphism of the ordered Čech cochains of `𝒪(d)` with the families of elements of
`twistChart` indexed by the strictly increasing tuples. -/
def twistOrdFamilyAddEquiv (R : Type u) [CommRing R] (n : ℕ) (d : ℤ) (p : ℕ) :
    CechCochains.OrdCochain (X := TopCat.of (AlgebraicGeometry.Proj (polyGrading R n)))
        (basicOpenXAtUniverse R n)
        (abSections (ProjectiveSpectrum.Proj.twistingSheaf (polyGrading R n) d)) p
      ≃+ ((i : OrdTuple n p) → twistChart R n d (Set.range i.1)) where
  toFun s i := ordInterChartAddEquiv R n d p (ordIndexUp n p i) (s (ordIndexUp n p i))
  invFun f i := (ordInterChartAddEquiv R n d p i).symm (f (ordIndexDown n p i))
  left_inv s := funext fun i => (ordInterChartAddEquiv R n d p i).symm_apply_apply (s i)
  right_inv f := funext fun i =>
    (ordInterChartAddEquiv R n d p (ordIndexUp n p i)).apply_symm_apply (f i)
  map_add' s t := funext fun i =>
    map_add (ordInterChartAddEquiv R n d p (ordIndexUp n p i)) (s _) (t _)

/-- The isomorphism of the ordered Čech cochains of `𝒪(d)` with `laurentCechCochains`. -/
def twistOrdCochainEquiv (R : Type u) [CommRing R] (n : ℕ) (d : ℤ) (p : ℕ) :
    CechCochains.OrdCochain (X := TopCat.of (AlgebraicGeometry.Proj (polyGrading R n)))
        (basicOpenXAtUniverse R n)
        (abSections (ProjectiveSpectrum.Proj.twistingSheaf (polyGrading R n) d)) p
      ≃+ laurentCechCochains R n d p :=
  (twistOrdFamilyAddEquiv R n d p).trans (ordChartEquiv R n d p).toAddEquiv.symm

/-- The family of the cochain `twistOrdCochainEquiv c` is `twistOrdFamilyAddEquiv c`. -/
theorem ordChartEquiv_twistOrdCochainEquiv (R : Type u) [CommRing R] (n : ℕ) (d : ℤ) (p : ℕ)
    (s : CechCochains.OrdCochain (X := TopCat.of (AlgebraicGeometry.Proj (polyGrading R n)))
      (basicOpenXAtUniverse R n)
      (abSections (ProjectiveSpectrum.Proj.twistingSheaf (polyGrading R n) d)) p) :
    ordChartEquiv R n d p (twistOrdCochainEquiv R n d p s) = twistOrdFamilyAddEquiv R n d p s :=
  (ordChartEquiv R n d p).apply_symm_apply _

/-! ### The differential -/

/-- The coefficients of a sum of integral multiples of elements of `twistChart`. -/
theorem coe_sum_zsmul (R : Type u) [CommRing R] (n : ℕ) (d : ℤ) {m : ℕ}
    (S : Set (Fin (n + 1))) (c : Fin m → ℤ) (w : Fin m → twistChart R n d S) :
    ((∑ j, c j • w j : twistChart R n d S) : (Fin (n + 1) → ℤ) →₀ R)
      = ∑ j, c j • (w j : (Fin (n + 1) → ℤ) →₀ R) :=
  (map_sum (twistChart R n d S).subtype _ Finset.univ).trans
    (Finset.sum_congr rfl fun j _ => map_zsmul (twistChart R n d S).subtype (c j) (w j))

/-- The isomorphism `twistOrdCochainEquiv` is compatible with the Čech differentials. -/
theorem twistOrdCochainEquiv_ordD (R : Type u) [CommRing R] (n : ℕ) (d : ℤ) (p : ℕ)
    (s : CechCochains.OrdCochain (X := TopCat.of (AlgebraicGeometry.Proj (polyGrading R n)))
      (basicOpenXAtUniverse R n)
      (abSections (ProjectiveSpectrum.Proj.twistingSheaf (polyGrading R n) d)) p) :
    twistOrdCochainEquiv R n d (p + 1)
        (CechCochains.ordD (X := TopCat.of (AlgebraicGeometry.Proj (polyGrading R n)))
          (basicOpenXAtUniverse R n)
          (abSections (ProjectiveSpectrum.Proj.twistingSheaf (polyGrading R n) d)) p s)
      = laurentCechDiffRestrict R n d p (twistOrdCochainEquiv R n d p s) := by
  refine (ordChartEquiv R n d (p + 1)).injective
    ((ordChartEquiv_twistOrdCochainEquiv R n d (p + 1) _).trans
      (funext fun i => Subtype.ext ?_))
  have hd : CechCochains.ordD (X := TopCat.of (AlgebraicGeometry.Proj (polyGrading R n)))
        (basicOpenXAtUniverse R n)
        (abSections (ProjectiveSpectrum.Proj.twistingSheaf (polyGrading R n) d)) p s
        (ordIndexUp n (p + 1) i)
      = ∑ j : Fin (p + 2), ((-1 : ℤ) ^ (j : ℕ)) •
          CechCochains.restr (X := TopCat.of (AlgebraicGeometry.Proj (polyGrading R n)))
            (abSections (ProjectiveSpectrum.Proj.twistingSheaf (polyGrading R n) d))
            (CechCochains.inter_le_omit (basicOpenXAtUniverse R n)
              (ordIndexUp n (p + 1) i).1 j)
            (s (ordIndexUp n p ⟨i.1 ∘ j.succAbove, i.2.comp (Fin.strictMono_succAbove j)⟩)) := rfl
  refine Eq.trans (congrArg Subtype.val
    ((congrArg (ordInterChartAddEquiv R n d (p + 1) (ordIndexUp n (p + 1) i)) hd).trans
      ((map_sum (ordInterChartAddEquiv R n d (p + 1) (ordIndexUp n (p + 1) i)) _
          Finset.univ).trans
        (Finset.sum_congr rfl fun j _ =>
          map_zsmul (ordInterChartAddEquiv R n d (p + 1) (ordIndexUp n (p + 1) i)) _ _)))) ?_
  refine Eq.trans (coe_sum_zsmul R n d (Set.range i.1) _ _) ?_
  refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_)
    (coe_ordChartEquiv_laurentCechDiffRestrict (twistOrdCochainEquiv R n d p s) i).symm
  refine congrArg (fun z : (Fin (n + 1) → ℤ) →₀ R => ((-1 : ℤ) ^ (j : ℕ)) • z) ?_
  refine Eq.trans (coe_ordInterChartAddEquiv_restr R n d
    (ordIndexUp n p ⟨i.1 ∘ j.succAbove, i.2.comp (Fin.strictMono_succAbove j)⟩)
    (ordIndexUp n (p + 1) i) (image_univ_succAbove_subset i.1 j)
    (CechCochains.inter_le_omit (basicOpenXAtUniverse R n) (ordIndexUp n (p + 1) i).1 j) _) ?_
  exact congrArg Subtype.val
    (congrFun (ordChartEquiv_twistOrdCochainEquiv R n d p s).symm
      ⟨i.1 ∘ j.succAbove, i.2.comp (Fin.strictMono_succAbove j)⟩)

end DCAG.ProjectiveSpace.Cohomology

end
