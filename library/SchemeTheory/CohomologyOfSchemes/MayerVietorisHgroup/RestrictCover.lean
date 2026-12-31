/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MayerVietorisHgroup/RestrictCover.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.MayerVietorisHgroup.AmbientOpen
public import Preliminaries.DerivedCategories.DerivedDeltaOfShortComplexHom

/-!
# Restriction of Mayer-Vietoris sequences

Let `W = U ∪ V` and `W' = U' ∪ V'` be opens of a ringed space with `W' ⊆ W`, `U' ⊆ U` and `V' ⊆ V`.
The restrictions commute with the connecting homomorphisms `Hⁿ(U ∩ V, F) ⟶ Hⁿ⁺¹(W, F)` and
`Hⁿ(U' ∩ V', F) ⟶ Hⁿ⁺¹(W', F)`.

## Main results

* `hrestrictNT_comp`: the restrictions on cohomology compose.
* `ambientDelta_restrict`: the restrictions commute with the connecting homomorphisms.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tag 01EB
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open DCAG.Cohomology.RestrictionCover

universe u

namespace DCAG.Cohomology.AmbientMayerVietoris

attribute [local instance 2000] CategoryTheory.Abelian.hasBinaryBiproducts
attribute [local instance]
  CategoryTheory.Limits.preservesBinaryBiproducts_of_preservesBinaryProducts

variable {X : TopCat.{u}} (O : Sheaf (Opens.grothendieckTopology X) RingCat.{u})

section ShortComplexHom

variable (W U V W' U' V' : Opens X) (hU : U ≤ W) (hV : V ≤ W) (hU' : U' ≤ W') (hV' : V' ≤ W')
  (hWW' : W' ≤ W) (hUU' : U' ≤ U) (hVV' : V' ≤ V)

/-- The pair of the restrictions from `U` to `U'` and from `V` to `V'`. -/
def restrictCoverMiddle :
    secF O U ⊞ secF O V ⟶ secF O U' ⊞ secF O V' :=
  biprod.map (secRestrict O hUU') (secRestrict O hVV')

include hUU' hVV' in
/-- The square of the morphism of short complexes at the first map: restricting from `W` to
the cover and then to the smaller cover is restricting from `W` to `W'` and then to the smaller
cover. -/
theorem ambientToCover_comp_restrictCoverMiddle :
    ambientToCover O W U V hU hV ≫ restrictCoverMiddle O U V U' V' hUU' hVV' =
      secRestrict O hWW' ≫ ambientToCover O W' U' V' hU' hV' := by
  refine biprod.hom_ext _ _ ?_ ?_ <;>
    simp only [ambientToCover, restrictCoverMiddle, Category.assoc, biprod.map_fst,
      biprod.map_snd, biprod.lift_fst_assoc, biprod.lift_snd_assoc, biprod.lift_fst,
      biprod.lift_snd, secRestrict_comp]

include hUU' hVV' in
/-- The square of the morphism of short complexes at the second map: the difference of the
two restrictions to the intersection is compatible with restricting the cover. -/
theorem restrictCoverMiddle_comp_ambientToIntersection
    (hI : U' ⊓ V' ≤ U ⊓ V) :
    ambientToIntersection O U V ≫ secRestrict O hI =
      restrictCoverMiddle O U V U' V' hUU' hVV' ≫ ambientToIntersection O U' V' := by
  refine biprod.hom_ext' _ _ ?_ ?_ <;>
    simp only [ambientToIntersection, restrictCoverMiddle, biprod.inl_desc_assoc,
      biprod.inr_desc_assoc, biprod.inl_map_assoc, biprod.inr_map_assoc, biprod.inl_desc,
      biprod.inr_desc, Preadditive.neg_comp,
      Preadditive.comp_neg, secRestrict_comp]

end ShortComplexHom

section Hgroup

variable [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [EnoughInjectives (SheafOfModules.{u} O)]

/-- The restrictions on cohomology compose, as natural transformations. -/
theorem hrestrictNT_comp {T U W : Opens X} (h₁ : U ≤ W) (h₂ : T ≤ U) (n : ℕ) :
    HrestrictNT O h₁ n ≫ HrestrictNT O h₂ n = HrestrictNT O (h₂.trans h₁) n := by
  unfold HrestrictNT
  rw [← NatTrans.rightDerived_comp, secRestrict_comp]

/-- The restrictions on the cohomology of a module compose. -/
theorem hrestrict_comp {T U W : Opens X} (h₁ : U ≤ W) (h₂ : T ≤ U) (n : ℕ)
    (F : SheafOfModules.{u} O) :
    Hrestrict O h₁ n F ≫ Hrestrict O h₂ n F = Hrestrict O (h₂.trans h₁) n F := by
  unfold Hrestrict
  rw [← NatTrans.comp_app, hrestrictNT_comp]

/-- The restriction of a class to `T` is the restriction to `T` of its restriction to `U`. -/
theorem hrestrict_comp_apply {T U W : Opens X} (h₁ : U ≤ W) (h₂ : T ≤ U) (h : T ≤ W) (n : ℕ)
    (F : SheafOfModules.{u} O) (x : (Hgroup O W n F : Type u)) :
    Hrestrict O h₂ n F (Hrestrict O h₁ n F x) = Hrestrict O h n F x := by
  have h' := congrArg (fun m : Hgroup O W n F ⟶ Hgroup O T n F ↦ m x)
    (hrestrict_comp O h₁ h₂ n F)
  simpa [AddCommGrpCat.comp_apply] using h'

/-- A class that is zero on an open is zero on every smaller open. -/
theorem hrestrict_eq_zero_of_restrict_eq_zero {T U W : Opens X} (h₁ : U ≤ W) (h₂ : T ≤ U)
    (h : T ≤ W) (n : ℕ) (F : SheafOfModules.{u} O) {x : (Hgroup O W n F : Type u)}
    (hx : Hrestrict O h₁ n F x = 0) : Hrestrict O h n F x = 0 := by
  rw [← hrestrict_comp_apply O h₁ h₂ h n F x, hx, map_zero]

variable (W U V W' U' V' : Opens X) (hU : U ≤ W) (hV : V ≤ W) (hU' : U' ≤ W') (hV' : V' ≤ W')
  (hUV : U ⊔ V = W) (hU'V' : U' ⊔ V' = W')
  (hWW' : W' ≤ W) (hUU' : U' ≤ U) (hVV' : V' ≤ V)

include hU hV hU' hV' hUV hU'V' hUU' hVV' in
/-- The restrictions commute with the connecting homomorphisms of the Mayer-Vietoris sequences. -/
theorem ambientDelta_restrict (hI : U' ⊓ V' ≤ U ⊓ V) (n : ℕ) :
    HrestrictNT O hI n ≫ ambientDelta O W' U' V' hU' hV' hU'V' n =
      ambientDelta O W U V hU hV hUV n ≫ HrestrictNT O hWW' (n + 1) :=
  CategoryTheory.rightDerivedDelta_comp_of_hom
    (ambientToCover O W U V hU hV) (ambientToIntersection O U V)
    (ambientToCover_comp_ambientToIntersection O W U V hU hV)
    (fun M hM ↦ ambientShortExact_on_injectives O W U V hU hV hUV M hM)
    (ambientToCover O W' U' V' hU' hV') (ambientToIntersection O U' V')
    (ambientToCover_comp_ambientToIntersection O W' U' V' hU' hV')
    (fun M hM ↦ ambientShortExact_on_injectives O W' U' V' hU' hV' hU'V' M hM)
    (secRestrict O hWW') (restrictCoverMiddle O U V U' V' hUU' hVV') (secRestrict O hI)
    (ambientToCover_comp_restrictCoverMiddle O W U V W' U' V' hU hV hU' hV' hWW' hUU' hVV')
    (restrictCoverMiddle_comp_ambientToIntersection O U V U' V' hUU' hVV' hI) n

include hU hV hU' hV' hUV hU'V' hUU' hVV' in
/-- The Mayer--Vietoris connecting morphism commutes with restriction of the cover, read on a
class. -/
theorem ambientDelta_restrict_apply (hI : U' ⊓ V' ≤ U ⊓ V) (n : ℕ) (G : SheafOfModules.{u} O)
    (θ : (Hgroup O (U ⊓ V) n G : Type u)) :
    (ambientDelta O W' U' V' hU' hV' hU'V' n).app G (Hrestrict O hI n G θ) =
      Hrestrict O hWW' (n + 1) G ((ambientDelta O W U V hU hV hUV n).app G θ) := by
  have h := congrArg (fun t : Hfunctor O (U ⊓ V) n ⟶ Hfunctor O W' (n + 1) ↦ t.app G θ)
    (ambientDelta_restrict O W U V W' U' V' hU hV hU' hV' hUV hU'V' hWW' hUU' hVV' hI n)
  simpa [Hrestrict, AddCommGrpCat.comp_apply] using h

end Hgroup

end DCAG.Cohomology.AmbientMayerVietoris
