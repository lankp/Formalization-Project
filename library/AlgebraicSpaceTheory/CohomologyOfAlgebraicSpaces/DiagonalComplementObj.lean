/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChowLemma/DiagonalComplementObj.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import SchemeTheory.MorphismsOfSchemes.QuasiFinite.BaseChange
public import SchemeTheory.Descent.GermSourceAndTarget.Flat
public import SchemeTheory.Descent.EtaleLocal.UnramifiedLocalAtSource
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.FibrePowerSite
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.RepresentableFibreProduct
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.SelfProdQuasiCompact
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSubspaceOfRepresentable

/-!
# The complement of the diagonals of a chart as a scheme

Let `c : W ⟶ X` be a separated étale chart of an algebraic space.

## Main definitions

* `AlgebraicGeometry.Space.SpacesEtale.diagonalComplementProj`: the projections `V ⟶ W` of a scheme
  `V` that is the complement of the diagonals in a fibre product of `W` over `X`.
* `AlgebraicGeometry.Space.SpacesEtale.diagonalComplementToOverProdObj`: its morphism to a fibre
  product over `S` of schemes that `W` maps to.

## Main results

* `AlgebraicGeometry.Space.SpacesEtale.exists_siteObj_iso_underlying_diagonalComplement`: the
  complement of the diagonals in the `n`-fold fibre product of `W` over `X` is a scheme `V`, for `n
  ≥ 1`.

## References

* [Stacks Project, Tag 089J](https://stacks.math.columbia.edu/tag/089J)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space.SpacesEtale

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (X : AlgebraicSpaces B S hS)

/-! ### Representability -/

/-- The first power of `U` over `X` is `U`. -/
def underlyingSelfProdOneIso (U : SpacesEtale B S hS X) :
    underlying B S hS X (selfProd B S hS X U 1) ≅ underlying B S hS X U :=
  (toSpaces B S hS X).mapIso (productUniqueIso fun _ : Fin 1 ↦ U)

/-- The powers `Uⁿ⁺¹` over `X` of a scheme `U` are schemes. -/
theorem isRepresentable_underlying_selfProd_succ (U : SpacesEtale B S hS X)
    (hU : (underlying B S hS X U).obj.IsRepresentable) :
    ∀ n : ℕ, (underlying B S hS X (selfProd B S hS X U (n + 1))).obj.IsRepresentable
  | 0 =>
      isRepresentable_of_natIso (underlying B S hS X U).obj
        ((ObjectProperty.ι (algebraicSpaceProperty B S hS)).mapIso
          (underlyingSelfProdOneIso B S hS X U).symm)
  | n + 1 =>
      have := isRepresentable_pullback_algebraicSpaces B S hS hU
        (isRepresentable_underlying_selfProd_succ U hU n) ((inclusion B S hS X).obj U).hom
          ((inclusion B S hS X).obj (selfProd B S hS X U (n + 1))).hom
      isRepresentable_of_natIso (pullback ((inclusion B S hS X).obj U).hom
          ((inclusion B S hS X).obj (selfProd B S hS X U (n + 1))).hom).obj
        ((ObjectProperty.ι (algebraicSpaceProperty B S hS)).mapIso
          (underlyingSelfProdSuccIso B S hS X U (n + 1))).symm

/-- The complement of the diagonals in the power `Uⁿ⁺¹` of a scheme `U` is a scheme. -/
theorem isRepresentable_underlying_diagonalComplement (U : SpacesEtale B S hS X)
    (hU : (underlying B S hS X U).obj.IsRepresentable) (n : ℕ)
    (hsep : IsSeparated B S hS U.obj.hom.hom) :
    (underlying B S hS X (diagonalComplement B S hS X U (n + 1) hsep)).obj.IsRepresentable :=
  isRepresentable_of_isOpenSubspace B S hS
    (isRepresentable_underlying_selfProd_succ B S hS X U hU n)
    (diagonalComplementSubspace B S hS X U (n + 1) hsep).1
    (diagonalComplementSubspace B S hS X U (n + 1) hsep).2

/-- The complement of the diagonals in the power `Uⁿ⁺¹` of a scheme `U` is represented by an object
of the site. -/
theorem exists_siteObj_iso_underlying_diagonalComplement (U : SpacesEtale B S hS X)
    (hU : (underlying B S hS X U).obj.IsRepresentable) (n : ℕ)
    (hsep : IsSeparated B S hS U.obj.hom.hom) :
    ∃ V : BigFppfOver B S hS, Nonempty (yoneda.obj V ≅
      (underlying B S hS X (diagonalComplement B S hS X U (n + 1) hsep)).obj) := by
  obtain ⟨V, ⟨r⟩⟩ :=
    (isRepresentable_underlying_diagonalComplement B S hS X U hU n hsep).has_representation
  exact ⟨V, ⟨r.toIso⟩⟩

/-! ### The projections -/

/-- The projection of the complement of the diagonals to the factor `i`. -/
def diagonalComplementπ (U : SpacesEtale B S hS X) (n : ℕ)
    (hsep : IsSeparated B S hS U.obj.hom.hom) (i : Fin n) :
    diagonalComplement B S hS X U n hsep ⟶ U :=
  diagonalComplementι B S hS X U n hsep ≫ Pi.π (fun _ : Fin n ↦ U) i

/-- The projection of the complement of the diagonals to the factor `i` is its inclusion in `Uⁿ`
followed by the projection of `Uⁿ`. -/
theorem hom_toSpaces_map_diagonalComplementπ (U : SpacesEtale B S hS X) (n : ℕ)
    (hsep : IsSeparated B S hS U.obj.hom.hom) (i : Fin n) :
    ((toSpaces B S hS X).map (diagonalComplementπ B S hS X U n hsep i)).hom =
      ((toSpaces B S hS X).map (diagonalComplementι B S hS X U n hsep)).hom ≫
        ((toSpaces B S hS X).map (Pi.π (fun _ : Fin n ↦ U) i)).hom :=
  hom_toSpaces_map_comp B S hS X _ _

/-- The projections of the complement of the diagonals are morphisms over `X`. -/
theorem hom_toSpaces_map_diagonalComplementπ_comp (U : SpacesEtale B S hS X) (n : ℕ)
    (hsep : IsSeparated B S hS U.obj.hom.hom) (i : Fin n) :
    ((toSpaces B S hS X).map (diagonalComplementπ B S hS X U n hsep i)).hom ≫
        U.obj.hom.hom =
      (diagonalComplement B S hS X U n hsep).obj.hom.hom :=
  hom_toSpaces_map_comp_structure B S hS X (diagonalComplementπ B S hS X U n hsep i)

/-! ### The case of a chart -/

/-- An étale chart of `X`, as an object of the site of étale algebraic spaces over `X`. -/
def chartObj (W : BigFppfOver B S hS) (c : yoneda.obj W ⟶ X.obj) (hc : IsEtale B S hS c) :
    SpacesEtale B S hS X :=
  ⟨Over.mk (ObjectProperty.homMk (P := algebraicSpaceProperty B S hS)
      (X := (⟨yoneda.obj W, isAlgebraicSpace_yoneda B S hS W⟩ : AlgebraicSpaces B S hS))
      (Y := X) c), hc⟩

section Projections

variable (W : BigFppfOver B S hS) (c : yoneda.obj W ⟶ X.obj) (hc : IsEtale B S hS c)
    (hsep : IsSeparated B S hS c) (n : ℕ) (V : BigFppfOver B S hS)
    (e : yoneda.obj V ≅ (underlying B S hS X
      (diagonalComplement B S hS X (chartObj B S hS X W c hc) n hsep)).obj)

/-- The projection `V ⟶ W` to the factor `i`, for a scheme `V` that represents the complement of the
diagonals. -/
def diagonalComplementProj (i : Fin n) : V ⟶ W :=
  yoneda.preimage ((e.hom ≫ ((toSpaces B S hS X).map
      (diagonalComplementπ B S hS X (chartObj B S hS X W c hc) n hsep i)).hom :
    yoneda.obj V ⟶ yoneda.obj W))

/-- The projection `V ⟶ W` is the projection of the complement of the diagonals. -/
theorem yoneda_map_diagonalComplementProj (i : Fin n) :
    yoneda.map (diagonalComplementProj B S hS X W c hc hsep n V e i) =
      ((e.hom ≫ ((toSpaces B S hS X).map
          (diagonalComplementπ B S hS X (chartObj B S hS X W c hc) n hsep i)).hom :
        yoneda.obj V ⟶ yoneda.obj W)) :=
  yoneda.map_preimage _

/-- The projections followed by the chart are the morphism `V ⟶ X`. -/
theorem yoneda_map_diagonalComplementProj_comp_chart (i : Fin n) :
    yoneda.map (diagonalComplementProj B S hS X W c hc hsep n V e i) ≫ c =
      e.hom ≫ (diagonalComplement B S hS X (chartObj B S hS X W c hc) n hsep).obj.hom.hom := by
  rw [yoneda_map_diagonalComplementProj]
  exact (Category.assoc _ _ _).trans (congrArg (fun k ↦ e.hom ≫ k)
    (hom_toSpaces_map_diagonalComplementπ_comp B S hS X
      (chartObj B S hS X W c hc) n hsep i))

/-- The projections `V ⟶ W` agree over `X`. -/
theorem yoneda_map_diagonalComplementProj_comp_chart_eq (i i' : Fin n) :
    yoneda.map (diagonalComplementProj B S hS X W c hc hsep n V e i) ≫ c =
      yoneda.map (diagonalComplementProj B S hS X W c hc hsep n V e i') ≫ c := by
  rw [yoneda_map_diagonalComplementProj_comp_chart,
    yoneda_map_diagonalComplementProj_comp_chart]

/-- The morphism from `V` to the fibre product of the `Y i` over `S` with the projections followed
by `j i : W ⟶ Y i` as components. -/
def diagonalComplementToOverProdObj (Y : Fin n → BigFppfOver B S hS) (j : ∀ i, W ⟶ Y i) :
    V ⟶ overProdObj B S hS Y :=
  overProdObjLift B S hS Y V
    fun i ↦ diagonalComplementProj B S hS X W c hc hsep n V e i ≫ j i

/-- The components of `diagonalComplementToOverProdObj`. -/
theorem diagonalComplementToOverProdObj_comp_π (Y : Fin n → BigFppfOver B S hS)
    (j : ∀ i, W ⟶ Y i) (i : Fin n) :
    diagonalComplementToOverProdObj B S hS X W c hc hsep n V e Y j ≫
        overProdObjπ B S hS Y i =
      diagonalComplementProj B S hS X W c hc hsep n V e i ≫ j i :=
  overProdObjLift_comp_π B S hS Y V _ i

/-- The scheme `V` is open in the `n`-fold fibre product of `W` over `X`. -/
theorem isOpenImmersion_diagonalComplementObjι :
    IsOpenImmersion B S hS (e.hom ≫ ((toSpaces B S hS X).map
      (diagonalComplementι B S hS X (chartObj B S hS X W c hc) n hsep)).hom) :=
  isOpenImmersion_comp B S hS _ _ (isOpenImmersion_of_isIso B S hS e.hom)
    (isOpenImmersion_diagonalComplementι B S hS X (chartObj B S hS X W c hc) n hsep)

include e in
/-- If `X` and the morphism `W ⟶ X` are quasi-compact, then `V` is quasi-compact. -/
theorem compactSpace_of_iso_underlying_diagonalComplement
    (hXqc : IsQuasiCompactSpace B S hS X.obj) (hcqc : IsQuasiCompact B S hS c) :
    CompactSpace ((BigFppfOver.toScheme B S hS).obj V) :=
  compactSpace_of_isQuasiCompactSpace_yoneda_obj B S hS
    (IsQuasiCompactSpace.of_iso B S hS
      (isQuasiCompactSpace_underlying_diagonalComplement B S hS X
        (chartObj B S hS X W c hc) hXqc hcqc n hsep) e.symm)

end Projections

end AlgebraicGeometry.Space.SpacesEtale

end
