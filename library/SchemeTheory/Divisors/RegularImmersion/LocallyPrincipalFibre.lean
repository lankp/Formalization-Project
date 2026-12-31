/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Divisors/RegularImmersion/LocallyPrincipalFibre.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import SchemeTheory.Divisors.Chart
public import SchemeTheory.Divisors.DivisorFlatPullback.Basic
public import SchemeTheory.Divisors.EffectiveCartier.RelativeDifference
public import SchemeTheory.Divisors.IdealSheafSections
public import SchemeTheory.Divisors.RegularImmersion.FibrePrincipalDictionary

/-!
# A locally principal closed subscheme with Cartier fibre

Let `f : X ⟶ S` be flat and locally of finite presentation, let `Z` be a closed subscheme of `X`
and let `x` be a point of `Z` whose fibre `Z_{f x}` is an effective Cartier divisor in a
neighbourhood of `x`.  If `Z` is locally principal near `x`, then `Z` agrees, on an affine open
neighbourhood of `x`, with a relative effective Cartier divisor over `S`.

## Main results

* `DCAG.Divisors.exists_affineOpen_isRegular_flat_quotient_of_mem_ideal`
* `DCAG.Divisors.isRelativeEffectiveCartierDivisor_of_isLocallyPrincipal_of_fibres`

## References

* [Stacks Project, Tag 062Y, part (3)](https://stacks.math.columbia.edu/tag/062Y)
* [Stacks Project, Tag 01WR](https://stacks.math.columbia.edu/tag/01WR)
* [Stacks Project, Tag 01WS](https://stacks.math.columbia.edu/tag/01WS)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open DCAG.AlgebraicGeometry
open DCAG.RingTheory.SpreadingOut

universe u

namespace DCAG.Divisors

variable {X S : Scheme.{u}}

/-! ### The chart -/

/-- Let `O` be the localization of the `A`-algebra `B` at the prime `q`. An element of `B` which is
a nonzerodivisor on the fibre of `O` over `A ∩ q` is one on the fibre of `B_q`. -/
private theorem isSMulRegular_fibre_atPrime {A B O : Type*} [CommRing A] [CommRing B] [CommRing O]
    [Algebra A B] [Algebra A O] [Algebra B O] [IsScalarTower A B O] (q : Ideal B) [q.IsPrime]
    [IsLocalization.AtPrime O q] (h : B) (P : Ideal O)
    (hP : P = (q.comap (algebraMap A B)).map (algebraMap A O))
    (hreg : IsSMulRegular (O ⧸ P) (Ideal.Quotient.mk P (algebraMap B O h))) :
    IsSMulRegular (Localization.AtPrime q ⧸
      (q.comap (algebraMap A B)).map (algebraMap A (Localization.AtPrime q)))
        (algebraMap B (Localization.AtPrime q) h) := by
  let e := IsLocalization.algEquiv q.primeCompl (Localization.AtPrime q) O
  have hmap : P = ((q.comap (algebraMap A B)).map (algebraMap A (Localization.AtPrime q))).map
      (e : Localization.AtPrime q →+* O) := by
    rw [hP, Ideal.map_map]
    exact congrArg (Ideal.map · _) ((e.restrictScalars A).toAlgHom.comp_algebraMap).symm
  let e' := Ideal.quotientEquivAlg _ P e hmap
  have hO : ∀ w : O ⧸ P, Ideal.Quotient.mk P (algebraMap B O h) • w = h • w := fun w =>
    (algebraMap_smul (O ⧸ P) (algebraMap B O h) w).trans (algebraMap_smul O h w)
  intro y z hyz
  refine e'.injective (hreg ?_)
  simpa only [hO, ← map_smul, algebraMap_smul] using congrArg e' hyz

/-- Let `U ⊆ f⁻¹W` with `U`, `W` affine, and let `g`, `h` be sections over `U`. If `h` is a
nonzerodivisor in `Γ(X, U)_g` with quotient flat over `Γ(S, W)`, then so is its restriction to
`D(g)`. -/
private theorem isRegular_and_flat_quotient_res_basicOpen (f : X ⟶ S) {W : S.Opens} {U : X.Opens}
    (hU : IsAffineOpen U) (hUW : U ≤ f ⁻¹ᵁ W) (g h : Γ(X, U)) [Algebra Γ(S, W) Γ(X, U)]
    (halg : algebraMap Γ(S, W) Γ(X, U) = (f.appLE W U hUW).hom)
    (hreg : IsSMulRegular (Localization.Away g) (algebraMap Γ(X, U) (Localization.Away g) h))
    (hflat : Module.Flat Γ(S, W)
      (Localization.Away g ⧸ Ideal.span {algebraMap Γ(X, U) (Localization.Away g) h}))
    {a : Γ(X, X.basicOpen g)} (ha : a = (X.presheaf.map (homOfLE (X.basicOpen_le g)).op).hom h) :
    IsRegular a ∧ RingHom.Flat ((Ideal.Quotient.mk (Ideal.span {a})).comp
      (f.appLE W (X.basicOpen g) ((X.basicOpen_le g).trans hUW)).hom) := by
  have _ := hU.isLocalization_basicOpen g
  let _ : Algebra Γ(S, W) Γ(X, X.basicOpen g) :=
    (f.appLE W (X.basicOpen g) ((X.basicOpen_le g).trans hUW)).hom.toAlgebra
  have _ : IsScalarTower Γ(S, W) Γ(X, U) Γ(X, X.basicOpen g) := .of_algebraMap_eq' <| by
    rw [halg]
    exact congrArg CommRingCat.Hom.hom (f.appLE_map hUW (homOfLE (X.basicOpen_le g)).op).symm
  let e := IsLocalization.algEquiv (.powers g) (Localization.Away g) Γ(X, X.basicOpen g)
  have he : e (algebraMap Γ(X, U) (Localization.Away g) h) = a := (e.commutes h).trans ha.symm
  have hspan : Ideal.span {a} = (Ideal.span {algebraMap Γ(X, U) (Localization.Away g) h}).map
      (e : Localization.Away g →+* Γ(X, X.basicOpen g)) := by
    rw [Ideal.map_span, Set.image_singleton]
    exact congrArg (fun b => Ideal.span {b}) he.symm
  refine ⟨he ▸ isRegular_ringEquiv e.toRingEquiv (isRegular_of_isSMulRegular hreg), ?_⟩
  exact RingHom.flat_algebraMap_iff.mpr (Module.Flat.of_linearEquiv (Ideal.quotientEquivAlg _ _
    (e.restrictScalars Γ(S, W)) hspan).symm.toLinearEquiv)

/-- Let `f : X ⟶ S` be flat and locally of finite presentation, let `Z` be a closed subscheme of
`X`, let `x` be a point of `Z`, and let `c` be a section of the ideal of `Z` on an affine open
neighbourhood `U₀` of `x` whose germ is a nonzerodivisor in the local ring of the fibre through `x`.
Then there is an affine open `V` with `x ∈ V ≤ U₀`, lying over an affine open `W` of the base, on
which the restriction of `c` is a nonzerodivisor whose quotient is flat over `Γ(S, W)`. -/
theorem exists_affineOpen_isRegular_flat_quotient_of_mem_ideal (f : X ⟶ S) [Flat f]
    [LocallyOfFinitePresentation f] (Z : X.IdealSheafData) (x : X) (hx : x ∈ Z.support)
    {U₀ : X.Opens} (hU₀ : IsAffineOpen U₀) (hxU₀ : x ∈ U₀) (c : Γ(X, U₀))
    (hc : c ∈ Z.ideal ⟨U₀, hU₀⟩)
    (hreg : IsSMulRegular
      (X.presheaf.stalk x ⧸ Ideal.map (f.stalkMap x).hom
        (IsLocalRing.maximalIdeal (S.presheaf.stalk (f x))))
      (Ideal.Quotient.mk
        (Ideal.map (f.stalkMap x).hom
          (IsLocalRing.maximalIdeal (S.presheaf.stalk (f x))))
        ((X.presheaf.germ U₀ x hxU₀).hom c))) :
    ∃ (W : S.Opens) (_hW : IsAffineOpen W) (V : X.Opens) (_hV : IsAffineOpen V)
      (hVW : V ≤ f ⁻¹ᵁ W) (hVU₀ : V ≤ U₀), x ∈ V ∧ ∃ a : Γ(X, V),
        a = (X.presheaf.map (homOfLE hVU₀).op).hom c ∧ IsRegular a ∧ RingHom.Flat
          ((Ideal.Quotient.mk (Ideal.span {a})).comp (f.appLE W V hVW).hom) := by
  obtain ⟨W, hW, hxW, -⟩ := Opens.isBasis_iff_nbhd.mp S.isBasis_affineOpens
    (show f x ∈ (⊤ : S.Opens) from trivial)
  obtain ⟨U, hU, hxU, hUle⟩ := Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens
    (show x ∈ U₀ ⊓ f ⁻¹ᵁ W from ⟨hxU₀, hxW⟩)
  have hUU₀ : U ≤ U₀ := fun _ hz => (hUle hz).1
  have hUW : U ≤ f ⁻¹ᵁ W := fun _ hz => (hUle hz).2
  let h : Γ(X, U) := (X.presheaf.map (homOfLE hUU₀).op).hom c
  have hhU : h ∈ Z.ideal ⟨U, hU⟩ := by
    rw [← Z.map_ideal (U := ⟨U, hU⟩) (V := ⟨U₀, hU₀⟩) hUU₀]
    exact Ideal.mem_map_of_mem _ hc
  let _ : Algebra Γ(S, W) Γ(X, U) := (f.appLE W U hUW).hom.toAlgebra
  have _ : Module.Flat Γ(S, W) Γ(X, U) := f.flat_appLE hW hU hUW
  have _ : Algebra.FinitePresentation Γ(S, W) Γ(X, U) := f.finitePresentation_appLE hW hU hUW
  have _ := (hU.primeIdealOf (⟨x, hxU⟩ : ↥U)).isPrime
  let _ : Algebra Γ(X, U) (X.presheaf.stalk x) := X.presheaf.algebra_section_stalk ⟨x, hxU⟩
  have _ : IsLocalization.AtPrime (X.presheaf.stalk x)
      (hU.primeIdealOf (⟨x, hxU⟩ : ↥U)).asIdeal := hU.isLocalization_stalk ⟨x, hxU⟩
  let _ : Algebra Γ(S, W) (X.presheaf.stalk x) :=
    ((X.presheaf.germ U x hxU).hom.comp (f.appLE W U hUW).hom).toAlgebra
  have _ : IsScalarTower Γ(S, W) Γ(X, U) (X.presheaf.stalk x) := .of_algebraMap_eq fun _ => rfl
  rw [← X.presheaf.germ_res_apply (homOfLE hUU₀) x hxU] at hreg
  obtain ⟨g, hg, hgreg, hgflat⟩ := exists_notMem_isSMulRegular_and_flat_quotient_away
    (A := Γ(S, W)) _ h (ideal_le_primeIdealOf Z hU hxU hx hhU) (isSMulRegular_fibre_atPrime _ h _
      (map_maximalIdeal_stalk_eq_map_comap_primeIdealOf f hW hU hUW hxU hxW) hreg)
  exact ⟨W, hW, X.basicOpen g, hU.basicOpen g, _, (X.basicOpen_le g).trans hUU₀,
    (X.mem_basicOpen g x hxU).mpr (isUnit_germ_of_notMem_primeIdealOf hU hxU hg), _, rfl,
    isRegular_and_flat_quotient_res_basicOpen f hU hUW g h rfl hgreg hgflat
      (ConcreteCategory.congr_hom (X.presheaf.map_comp _ _) c)⟩

/-- Let `f : X ⟶ S` be flat and locally of finite presentation, let `Z` be a closed subscheme of `X`
and let `x` be a point of `Z` whose fibre over `f x` is an effective Cartier divisor in a
neighbourhood of `x`. If the ideal of `Z` is principal on some affine open neighbourhood of `x`,
then there is an affine open `V ∋ x` lying over an affine open `W` of the base on which the ideal of
`Z` is generated by a nonzerodivisor with flat quotient. -/
theorem exists_affineOpen_isRegular_ideal_eq_span_of_fibre (f : X ⟶ S) [Flat f]
    [LocallyOfFinitePresentation f] (Z : X.IdealSheafData) (x : X) (hx : x ∈ Z.support)
    (hprin : ∃ U : X.affineOpens, x ∈ (U : X.Opens) ∧ (Z.ideal U).IsPrincipal)
    (hfib : ∃ V : (f.fiber (f x)).Opens, f.asFiber x ∈ V ∧
      IsEffectiveCartierDivisor ((Z.comap (f.fiberι (f x))).comap V.ι)) :
    ∃ (W : S.Opens) (_hW : IsAffineOpen W) (V : X.Opens) (hV : IsAffineOpen V)
      (hVW : V ≤ f ⁻¹ᵁ W), x ∈ V ∧ ∃ a : Γ(X, V), IsRegular a ∧
        Z.ideal ⟨V, hV⟩ = Ideal.span {a} ∧ RingHom.Flat
          ((Ideal.Quotient.mk (Ideal.span {a})).comp (f.appLE W V hVW).hom) := by
  obtain ⟨U₀, hxU₀, h₀, hh₀⟩ := hprin
  have hc : h₀ ∈ Z.ideal U₀ := by
    rw [hh₀]
    exact Ideal.mem_span_singleton_self h₀
  have hstalk : stalkIdeal Z x hx
      = Ideal.span {(X.presheaf.germ (U₀ : X.Opens) x hxU₀).hom h₀} := by
    rw [stalkIdeal_eq_map_germ Z x hx U₀.2 hxU₀, hh₀, Ideal.map_span, Set.image_singleton]
  obtain ⟨W, hW, V, hV, hVW, hVU₀, hxV, a, hadef, hareg, hflat⟩ :=
    exists_affineOpen_isRegular_flat_quotient_of_mem_ideal f Z x hx U₀.2 hxU₀ h₀ hc
      (isSMulRegular_quotient_of_isEffectiveCartierDivisor_fibre f Z x hx hfib _ hstalk)
  refine ⟨W, hW, V, hV, hVW, hxV, a, hareg, ?_, hflat⟩
  exact (ideal_eq_span_res (W := ⟨V, hV⟩) hVU₀ hh₀).trans (congrArg (Ideal.span {·}) hadef.symm)

/-! ### The global statement -/

/-- A locally principal closed subscheme of a scheme flat and locally of finite presentation over
`S`, all of whose fibres are effective Cartier divisors, is a relative effective Cartier divisor
over `S`. -/
@[stacks 062Y "locally_principal_global_case", ega "IV 21.15.3.3" "forward direction"]
theorem isRelativeEffectiveCartierDivisor_of_isLocallyPrincipal_of_fibres (f : X ⟶ S) [Flat f]
    [LocallyOfFinitePresentation f] (Z : X.IdealSheafData) (hZ : IsLocallyPrincipal Z)
    (hfib : ∀ s : S, IsEffectiveCartierDivisor (Z.comap (f.fiberι s))) :
    IsRelativeEffectiveCartierDivisor f Z := by
  have hchart : ∀ x : X, x ∈ Z.support →
      ∃ (W : S.Opens) (_hW : IsAffineOpen W) (V : X.Opens) (hV : IsAffineOpen V)
        (hVW : V ≤ f ⁻¹ᵁ W), x ∈ V ∧ ∃ a : Γ(X, V), IsRegular a ∧
          Z.ideal ⟨V, hV⟩ = Ideal.span {a} ∧ RingHom.Flat
            ((Ideal.Quotient.mk (Ideal.span {a})).comp (f.appLE W V hVW).hom) := by
    intro x hx
    refine exists_affineOpen_isRegular_ideal_eq_span_of_fibre f Z x hx (hZ x) ?_
    exact ⟨⊤, trivial, isPullbackDefined_of_flat (⊤ : (f.fiber (f x)).Opens).ι _ (hfib (f x))⟩
  refine ⟨isEffectiveCartierDivisor_of_forall_mem_support Z fun x hx => ?_, ?_⟩
  · obtain ⟨W, hW, V, hV, hVW, hxV, a, hareg, hideal, -⟩ := hchart x hx
    exact ⟨⟨V, hV⟩, a, hxV, hideal, isRegular_iff_mem_nonZeroDivisors.mp hareg⟩
  · refine flat_subschemeι_comp_of_forall_exists f Z fun x hx => ?_
    obtain ⟨W, hW, V, hV, hVW, hxV, a, -, hideal, hflat⟩ := hchart x hx
    exact ⟨⟨W, hW⟩, ⟨V, hV⟩, hVW, hxV, hideal ▸ hflat⟩

end DCAG.Divisors

end
