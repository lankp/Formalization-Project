/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Divisors/RegularImmersion/FlatCartierFibre.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.Divisors.RegularImmersion.LocallyPrincipalFibre

/-!
# A closed subscheme flat over the base with Cartier fibre

Let `f : X ⟶ S` be flat and locally of finite presentation, let `Z` be a closed subscheme of `X`
of finite presentation over `X` and let `x` be a point of `Z` at which `Z` is flat over `S` and
whose fibre `Z_{f x}` is an effective Cartier divisor in a neighbourhood of `x`.  Then `Z` is
*locally principal* near `x`, and therefore agrees on an affine open neighbourhood of `x` with a
relative effective Cartier divisor over `S`.

## Main results

* `DCAG.Divisors.stalkIdeal_comap_fiberι_eq_map`: the ideal that the fibre of a closed subscheme `Z`
  of `X` cuts out in the local ring of the fibre at a point `x` is the image of the ideal that `Z`
  cuts out in `𝒪_{X, x}`
* `DCAG.Divisors.exists_mem_stalkIdeal_map_eq_span_of_fibre`
* `DCAG.Divisors.exists_affineOpen_ideal_isPrincipal_of_fibre`
* `DCAG.Divisors.isRelativeEffectiveCartierDivisor_of_flat_of_fibres`

## References

* [Stacks Project, Tag 062Y, part (2)](https://stacks.math.columbia.edu/tag/062Y)
* [Stacks Project, Tag 046Y](https://stacks.math.columbia.edu/tag/046Y)
* [Stacks Project, Tag 02FV](https://stacks.math.columbia.edu/tag/02FV)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open DCAG.AlgebraicGeometry
open DCAG.RingTheory.SpreadingOut

universe u

namespace DCAG.Divisors

variable {X S : Scheme.{u}}

/-! ### The ideal cut out in a local ring of the fibre -/

/-- A point of a closed subscheme is a point of its fibre. -/
theorem mem_support_comap_fiberι (f : X ⟶ S) (Z : X.IdealSheafData) (x : X)
    (hx : x ∈ Z.support) : f.asFiber x ∈ (Z.comap (f.fiberι (f x))).support := by
  have hgφsupp : f.fiberι (f x) (f.asFiber x) ∈ Z.support := by
    rw [f.fiberι_asFiber x]; exact hx
  rw [Scheme.IdealSheafData.support_comap]
  exact hgφsupp

/-- The ideal that the fibre of a closed subscheme `Z` of `X` cuts out in the local ring of the
fibre at a point `x` is the image of the ideal that `Z` cuts out in `𝒪_{X, x}`. -/
theorem stalkIdeal_comap_fiberι_eq_map (f : X ⟶ S) (Z : X.IdealSheafData) (x : X)
    (hx : x ∈ Z.support)
    (hx' : f.asFiber x ∈ (Z.comap (f.fiberι (f x))).support) :
    stalkIdeal (Z.comap (f.fiberι (f x))) (f.asFiber x) hx'
      = Ideal.map ((quotientStalkEquivFiberStalk f x).toRingHom.comp
          (Ideal.Quotient.mk (Ideal.map (f.stalkMap x).hom
            (IsLocalRing.maximalIdeal (S.presheaf.stalk (f x)))))) (stalkIdeal Z x hx) := by
  have hgφ : f.fiberι (f x) (f.asFiber x) = x := f.fiberι_asFiber x
  have hgφsupp : f.fiberι (f x) (f.asFiber x) ∈ Z.support := by rw [hgφ]; exact hx
  set P : Ideal (X.presheaf.stalk x) := Ideal.map (f.stalkMap x).hom
    (IsLocalRing.maximalIdeal (S.presheaf.stalk (f x))) with hP
  have hcomp : ((f.fiberι (f x)).stalkMap (f.asFiber x)).hom.comp
        (X.presheaf.stalkCongr (Inseparable.of_eq hgφ.symm)).hom.hom
      = (quotientStalkEquivFiberStalk f x).toRingHom.comp (Ideal.Quotient.mk P) :=
    RingHom.ext fun b => (quotientStalkEquivFiberStalk_mk f x b).symm
  rw [stalkIdeal_comap Z (f.fiberι (f x)) (f.asFiber x) hx' hgφsupp,
    ← stalkIdeal_congr Z hgφ.symm hx hgφsupp, Ideal.map_map, hcomp]

/-! ### The fibre dictionary, without local principality -/

/-- An ideal whose extension along a ring isomorphism is principal is principal. -/
private theorem eq_span_of_map_eq_span {R T : Type*} [CommRing R] [CommRing T] (e : R ≃+* T)
    (J : Ideal R) (b : T) (h : J.map (e : R →+* T) = Ideal.span {b}) :
    J = Ideal.span {e.symm b} := by
  exact (Ideal.map_of_equiv e).symm.trans ((congrArg (Ideal.map (e.symm : T →+* R)) h).trans
    ((Ideal.map_span _ _).trans (congrArg Ideal.span Set.image_singleton)))

/-- Let `f : X ⟶ S` be a morphism of schemes, let `Z` be a closed subscheme of `X` and let `x` be a
point of `Z` whose fibre over `f x` is, near `x`, an effective Cartier divisor. Then the ideal that
`Z` cuts out in `𝒪_{X, x}` contains an element whose class modulo the extended maximal ideal of
`𝒪_{S, f x}` is a nonzerodivisor and generates the image of that ideal, which is a proper ideal. -/
theorem exists_mem_stalkIdeal_map_eq_span_of_fibre (f : X ⟶ S) (Z : X.IdealSheafData) (x : X)
    (hx : x ∈ Z.support)
    (hfib : ∃ V : (f.fiber (f x)).Opens, f.asFiber x ∈ V ∧
      IsEffectiveCartierDivisor ((Z.comap (f.fiberι (f x))).comap V.ι)) :
    ∃ h ∈ stalkIdeal Z x hx,
      IsSMulRegular (X.presheaf.stalk x ⧸ Ideal.map (f.stalkMap x).hom
          (IsLocalRing.maximalIdeal (S.presheaf.stalk (f x))))
        (Ideal.Quotient.mk (Ideal.map (f.stalkMap x).hom
          (IsLocalRing.maximalIdeal (S.presheaf.stalk (f x)))) h) ∧
      (stalkIdeal Z x hx).map (Ideal.Quotient.mk (Ideal.map (f.stalkMap x).hom
          (IsLocalRing.maximalIdeal (S.presheaf.stalk (f x)))))
        = Ideal.span {Ideal.Quotient.mk (Ideal.map (f.stalkMap x).hom
          (IsLocalRing.maximalIdeal (S.presheaf.stalk (f x)))) h} ∧
      Ideal.span {Ideal.Quotient.mk (Ideal.map (f.stalkMap x).hom
          (IsLocalRing.maximalIdeal (S.presheaf.stalk (f x)))) h} ≠ ⊤ := by
  obtain ⟨V, hφV, hcartier⟩ := hfib
  have hφsupp := mem_support_comap_fiberι f Z x hx
  have hVsupp : (⟨f.asFiber x, hφV⟩ : V.toScheme) ∈
      ((Z.comap (f.fiberι (f x))).comap V.ι).support := by
    rw [Scheme.IdealSheafData.support_comap]
    exact hφsupp
  obtain ⟨b, hbspan, hbreg⟩ := exists_isRegular_stalkIdeal_eq_span_of_isOpenImmersion
    (Z.comap (f.fiberι (f x))) V.ι ⟨f.asFiber x, hφV⟩ (f.asFiber x) rfl hVsupp hφsupp hcartier
  have hkey := stalkIdeal_comap_fiberι_eq_map f Z x hx hφsupp
  rw [← Ideal.map_map, hbspan] at hkey
  set ψ := quotientStalkEquivFiberStalk f x with hψ
  have hspan' := eq_span_of_map_eq_span ψ _ b hkey.symm
  obtain ⟨h, hhmem, hhmk⟩ := (Ideal.mem_map_iff_of_surjective _
    Ideal.Quotient.mk_surjective).mp (hspan'.ge (Ideal.mem_span_singleton_self (ψ.symm b)))
  refine ⟨h, hhmem, ?_, ?_, ?_⟩
  · rw [hhmk]
    exact (isRegular_ringEquiv ψ.symm hbreg).left.isSMulRegular
  · rw [hspan', hhmk]
  · rw [hhmk]
    intro htop
    refine stalkIdeal_ne_top (Z.comap (f.fiberι (f x))) (f.asFiber x) hφsupp ?_
    rw [hbspan, Ideal.span_singleton_eq_top]
    have hunit := (Ideal.span_singleton_eq_top.mp htop).map ψ
    rwa [ψ.apply_symm_apply] at hunit

/-! ### The chart on which the ideal is principal -/

/-- Let `f : X ⟶ S` be flat and locally of finite presentation, let `Z` be a closed subscheme of `X`
of finite presentation over `X` and let `x` be a point of `Z` at which `Z` is flat over `S` and
whose fibre over `f x` is an effective Cartier divisor in a neighbourhood of `x`. Then the ideal of
`Z` is principal on an affine open neighbourhood of `x`. -/
theorem exists_affineOpen_ideal_isPrincipal_of_fibre (f : X ⟶ S) [Flat f]
    [LocallyOfFinitePresentation f] (Z : X.IdealSheafData)
    [LocallyOfFinitePresentation Z.subschemeι] (x : X) (hx : x ∈ Z.support)
    (hfib : ∃ V : (f.fiber (f x)).Opens, f.asFiber x ∈ V ∧
      IsEffectiveCartierDivisor ((Z.comap (f.fiberι (f x))).comap V.ι))
    (hflat : ((Z.subschemeι ≫ f).stalkMap (⟨x, hx⟩ : Z.subscheme)).hom.Flat) :
    ∃ U : X.affineOpens, x ∈ (U : X.Opens) ∧ (Z.ideal U).IsPrincipal := by
  obtain ⟨h, hmem, hreg, hspan, hne⟩ := exists_mem_stalkIdeal_map_eq_span_of_fibre f Z x hx hfib
  set P := Ideal.map (f.stalkMap x).hom (IsLocalRing.maximalIdeal (S.presheaf.stalk (f x)))
  have hseq : RingTheory.Sequence.IsRegular (X.presheaf.stalk x ⧸ P)
      (List.ofFn fun _ : Fin 1 => Ideal.Quotient.mk P h) := by
    rw [List.ofFn_const, List.replicate_one]
    refine ⟨(RingTheory.Sequence.isWeaklyRegular_singleton_iff _ _).2 hreg, ?_⟩
    rw [Ideal.ofList_singleton, Ideal.smul_eq_mul, Ideal.mul_top]
    exact hne.symm
  have hle : stalkIdeal Z x hx ≤ Ideal.span (Set.range fun _ : Fin 1 => h) ⊔ P := by
    rw [Set.range_unique, ← Ideal.mk_ker (I := P),
      ← Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, ← Ideal.map_le_iff_le_comap,
      hspan, Ideal.map_span, Set.image_singleton]
  obtain ⟨V, hV, hxV, -, c, hc, -⟩ := exists_affineOpen_isWeaklyRegular_ideal_of_stalk f Z x hx
    hflat (fun _ : Fin 1 => h) (fun _ => hmem) hseq hle ⊤ trivial
  exact ⟨⟨V, hV⟩, hxV, ⟨c default, hc.trans (congrArg Ideal.span Set.range_unique)⟩⟩

/-! ### The global statement -/

/-- A closed subscheme of a scheme flat and locally of finite presentation over `S`, itself flat
and locally of finite presentation over `S`, all of whose fibres are effective Cartier divisors, is
a relative effective Cartier divisor over `S`. -/
@[stacks 062Y "flat_fibres_global_case", ega "IV 21.15.3.3" "converse"]
theorem isRelativeEffectiveCartierDivisor_of_flat_of_fibres (f : X ⟶ S) [Flat f]
    [LocallyOfFinitePresentation f] (Z : X.IdealSheafData) [Flat (Z.subschemeι ≫ f)]
    [LocallyOfFinitePresentation (Z.subschemeι ≫ f)]
    (hfib : ∀ s : S, IsEffectiveCartierDivisor (Z.comap (f.fiberι s))) :
    IsRelativeEffectiveCartierDivisor f Z := by
  have _ : LocallyOfFinitePresentation Z.subschemeι :=
    locallyOfFinitePresentation_of_comp Z.subschemeι f
  refine ⟨isEffectiveCartierDivisor_of_forall_mem_support Z fun x hx => ?_, inferInstance⟩
  have hfibx : ∃ V : (f.fiber (f x)).Opens, f.asFiber x ∈ V ∧
      IsEffectiveCartierDivisor ((Z.comap (f.fiberι (f x))).comap V.ι) :=
    ⟨⊤, trivial, isPullbackDefined_of_flat (⊤ : (f.fiber (f x)).Opens).ι _ (hfib (f x))⟩
  have hflatx : ((Z.subschemeι ≫ f).stalkMap (⟨x, hx⟩ : Z.subscheme)).hom.Flat :=
    Flat.stalkMap (Z.subschemeι ≫ f) (⟨x, hx⟩ : Z.subscheme)
  obtain ⟨W, hW, V, hV, hVW, hxV, a, hareg, hideal, -⟩ :=
    exists_affineOpen_isRegular_ideal_eq_span_of_fibre f Z x hx
      (exists_affineOpen_ideal_isPrincipal_of_fibre f Z x hx hfibx hflatx) hfibx
  exact ⟨⟨V, hV⟩, a, hxV, hideal, isRegular_iff_mem_nonZeroDivisors.mp hareg⟩

end DCAG.Divisors

end
