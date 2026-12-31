/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MoreMorphisms/CohenMacaulaySlice/RegularSequenceSlice.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.Divisors.Chart
public import SchemeTheory.MoreOnMorphisms.CohenMacaulaySlice.Comap
public import SchemeTheory.MoreOnMorphisms.CohenMacaulaySlice.Immersions
public import SchemeTheory.MoreOnMorphisms.CohenMacaulaySlice.Lifting
public import SchemeTheory.MoreOnMorphisms.CohenMacaulaySlice.ZeroScheme

/-!
# Slicing a flat morphism by a regular sequence

## Main results

* `DCAG.AlgebraicGeometry.exists_affineOpen_regularImmersion_flat_of_isRegular_fiber`: let `f : X ⟶
  S` be locally of finite presentation and flat at `x`, and let `h₁, …, h_r ∈ 𝒪_{X, x}` form a
  regular sequence in the local ring of the fibre at `x`. Then on an affine open neighbourhood `U`
  of `x` they are the germs of sections whose zero scheme is regularly immersed in `U`, also after
  base change, and flat and locally of finite presentation over `S`.

## References

* [Stacks Project, Lemma 37.23.2 (Tag 06LI)](https://stacks.math.columbia.edu/tag/06LI)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace AlgebraicGeometry
open RingTheory.Sequence

open DCAG.AlgebraicGeometry.RegularIdealSheaf

namespace DCAG.AlgebraicGeometry

universe u

/-- The zero scheme of finitely many global sections of an affine scheme is locally of finite
presentation over it. -/
private theorem locallyOfFinitePresentation_subschemeι_ofIdealTop_ofList {X : Scheme.{u}}
    [IsAffine X] (l : List Γ(X, ⊤)) :
    LocallyOfFinitePresentation (Scheme.IdealSheafData.ofIdealTop (Ideal.ofList l)).subschemeι :=
  locallyOfFinitePresentation_subschemeι_ofIdealTop _ (Submodule.fg_span (List.finite_toSet _))

/-- Let `X` be affine, flat and locally of finite presentation over `S`, and let `a₁, …, a_r` be
global sections of `X` whose germs at `x` form a regular sequence in the local ring of the fibre.
Then `x` lies on the zero scheme of the sections, and the zero scheme is flat over `S` at `x`. -/
private theorem exists_mem_support_flat_of_isRegular_fiber {X S : Scheme.{u}} [IsAffine X]
    (f : X ⟶ S) [Flat f] [LocallyOfFinitePresentation f] (x : X) {r : ℕ} (a : Fin r → Γ(X, ⊤))
    (hr : IsRegular ((f.fiber (f x)).presheaf.stalk (f.asFiber x))
      (List.ofFn fun j ↦ ((f.fiberι (f x)).stalkMap (f.asFiber x)).hom
        ((f.fiberι_asFiber x).symm ▸ X.presheaf.germ ⊤ x trivial (a j)))) :
    ∃ hx : x ∈ (Scheme.IdealSheafData.ofIdealTop (Ideal.ofList (List.ofFn a))).support,
      (((Scheme.IdealSheafData.ofIdealTop (Ideal.ofList (List.ofFn a))).subschemeι ≫ f).stalkMap
        ⟨x, hx⟩).hom.Flat := by
  obtain ⟨hreg, hquot⟩ := isRegular_stalk_and_flatQuotients_of_isRegular_fiber f x
    (Flat.stalkMap f x) (fun j ↦ X.presheaf.germ ⊤ x trivial (a j)) hr
  have hmap : List.ofFn (fun j ↦ X.presheaf.germ ⊤ x trivial (a j)) =
      (List.ofFn a).map (X.presheaf.germ ⊤ x trivial) := List.map_ofFn.symm
  have hq := hquot r
  rw [List.take_of_length_le (by simp), hmap] at hq
  rw [hmap] at hreg
  have hx := mem_support_ofIdealTop_of_isRegular_germ x (List.ofFn a) hreg
  exact ⟨hx, flat_stalkMap_subschemeι_comp_of_flat_quotient f (List.ofFn a) x hx hq⟩

/-- Let `f : X ⟶ S` be locally of finite type with `X` affine, and let `a₁, …, a_r` be global
sections of `X` whose germs at `x` form a regular sequence in the local ring of the fibre. Then
their zero scheme is quasi-regularly immersed in the fibre near `x`. -/
private theorem exists_isQuasiRegularImmersion_fiber {X S : Scheme.{u}} [IsAffine X] (f : X ⟶ S)
    [LocallyOfFiniteType f] (x : X) {r : ℕ} (a : Fin r → Γ(X, ⊤))
    (hr : IsRegular ((f.fiber (f x)).presheaf.stalk (f.asFiber x))
      (List.ofFn fun j ↦ ((f.fiberι (f x)).stalkMap (f.asFiber x)).hom
        ((f.fiberι_asFiber x).symm ▸ X.presheaf.germ ⊤ x trivial (a j)))) :
    ∃ V : (f.fiber (f x)).Opens, f.asFiber x ∈ V ∧ IsQuasiRegularImmersion
      (((Scheme.IdealSheafData.ofIdealTop (Ideal.ofList (List.ofFn a))).comap
        (f.fiberι (f x))).comap V.ι).subschemeι := by
  rw [comap_ofIdealTop_ofList_ofFn]
  refine exists_mem_isQuasiRegularImmersion_of_isRegular_germ (isLocallyNoetherian_fiber f (f x))
    _ (f.asFiber x) ?_
  simp only [← germ_fiberι_appTop_apply] at hr
  rwa [List.map_ofFn]

/-- Let `X` be affine, flat and locally of finite presentation over `S`, and let `a₁, …, a_r` be
global sections of `X` whose germs at `x` form a regular sequence in the local ring of the fibre.
Then `x` lies on the zero scheme of the sections, and near `x` the zero scheme is a relative
quasi-regular immersion over `S` and a regular immersion. -/
private theorem exists_open_relativeQuasiRegular_ofIdealTop {X S : Scheme.{u}} [IsAffine X]
    (f : X ⟶ S) [Flat f] [LocallyOfFinitePresentation f] (x : X) {r : ℕ} (a : Fin r → Γ(X, ⊤))
    (hr : IsRegular ((f.fiber (f x)).presheaf.stalk (f.asFiber x))
      (List.ofFn fun j ↦ ((f.fiberι (f x)).stalkMap (f.asFiber x)).hom
        ((f.fiberι_asFiber x).symm ▸ X.presheaf.germ ⊤ x trivial (a j)))) :
    x ∈ (Scheme.IdealSheafData.ofIdealTop (Ideal.ofList (List.ofFn a))).support ∧
      ∃ U : X.Opens, x ∈ U ∧
        IsRelativeQuasiRegularImmersion (U.ι ≫ f)
            ((Scheme.IdealSheafData.ofIdealTop
              (Ideal.ofList (List.ofFn a))).comap U.ι).subschemeι ∧
          IsRegularImmersion ((Scheme.IdealSheafData.ofIdealTop
            (Ideal.ofList (List.ofFn a))).comap U.ι).subschemeι :=
  have ⟨hx, hflat⟩ := exists_mem_support_flat_of_isRegular_fiber f x a hr
  have := locallyOfFinitePresentation_subschemeι_ofIdealTop_ofList (List.ofFn a)
  ⟨hx, exists_isRelativeQuasiRegularImmersion_of_fiber f _ x hx
    (exists_isQuasiRegularImmersion_fiber f x a hr) hflat⟩

/-- Let the zero scheme of global sections `a₁, …, a_r` of an affine scheme `U` over `S` be
regularly immersed, and flat over `S`, on an open `O`. If `j : V ⟶ U` is an open immersion of an
affine scheme into `O`, then the zero scheme of the pullbacks of the `a_i` to `V` is regularly
immersed, and flat over `S`. -/
private theorem isRegularImmersion_and_flat_ofIdealTop_comp {U V S : Scheme.{u}} [IsAffine U]
    (g : U ⟶ S) (j : V ⟶ U) [IsOpenImmersion j] {r : ℕ} (a : Fin r → Γ(U, ⊤)) {O : U.Opens}
    (hj : Set.range j ⊆ O)
    (hreg : IsRegularImmersion ((Scheme.IdealSheafData.ofIdealTop
      (Ideal.ofList (List.ofFn a))).comap O.ι).subschemeι)
    (hflat : Flat (((Scheme.IdealSheafData.ofIdealTop
      (Ideal.ofList (List.ofFn a))).comap O.ι).subschemeι ≫ O.ι ≫ g)) :
    IsRegularImmersion (Scheme.IdealSheafData.ofIdealTop
        (Ideal.ofList (List.ofFn (j.appTop.hom ∘ a)))).subschemeι ∧
      Flat ((Scheme.IdealSheafData.ofIdealTop
        (Ideal.ofList (List.ofFn (j.appTop.hom ∘ a)))).subschemeι ≫ j ≫ g) := by
  let k := IsOpenImmersion.lift O.ι j (by simpa using hj)
  have hk : k ≫ O.ι = j := IsOpenImmersion.lift_fac _ _ _
  have : IsOpenImmersion (k ≫ O.ι) := hk ▸ inferInstance
  have : IsOpenImmersion k := IsOpenImmersion.of_comp k O.ι
  rw [← comap_ofIdealTop_ofList_ofFn, ← hk, Scheme.IdealSheafData.comap_comp, Category.assoc]
  exact ⟨isRegularImmersion_comap_of_isOpenImmersion _ k hreg, flat_comap_of_isOpenImmersion _ _ k⟩

/-- Let `f : X ⟶ S` be locally of finite presentation and flat at `x : X`, and let `h : Fin r →
𝒪_{X, x}` be a family whose image in the local ring of the fibre `X_{f x}` at `x` is a regular
sequence. Then there is an affine open `U` containing `x` and global sections `a : Fin r → Γ(U, ⊤)`
whose germs at `x` are the `h i`, such that `x` lies on the zero scheme `V(a)`, the closed immersion
of `V(a)` into `U` is a regular immersion, `V(a)` is flat and locally of finite presentation over
`S`, and the base change of the immersion along any `S' ⟶ S` is again a regular immersion. -/
@[stacks 06LI, ega "IV 11.3.8" "c) ⇒ b') for F = O_X"]
theorem exists_affineOpen_regularImmersion_flat_of_isRegular_fiber
    {X S : Scheme.{u}} (f : X ⟶ S) (x : X) {r : ℕ}
    (h : Fin r → X.presheaf.stalk x) [LocallyOfFinitePresentation f]
    (hflat : IsFlatAt f.toLRSHom.toShHom x)
    (hregular : RingTheory.Sequence.IsRegular
      ((f.fiber (f x)).presheaf.stalk (f.asFiber x))
      (List.ofFn fun i : Fin r ↦
        ((f.fiberι (f x)).stalkMap (f.asFiber x)).hom ((f.fiberι_asFiber x).symm ▸ h i))) :
    ∃ (U : X.affineOpens) (hx : x ∈ U.1) (a : Fin r → Γ(U.1.toScheme, ⊤)),
      let y : U.1.toScheme := ⟨x, hx⟩
      let I : U.1.toScheme.IdealSheafData :=
        Scheme.IdealSheafData.ofIdealTop (Ideal.ofList (List.ofFn a))
      (∀ i : Fin r, (U.1.ι.stalkMap y).hom ((show U.1.ι y = x by rfl).symm ▸ h i) =
          U.1.toScheme.presheaf.germ ⊤ y (by trivial) (a i)) ∧
      y ∈ I.support ∧
      IsRegularImmersion I.subschemeι ∧
      Flat (I.subschemeι ≫ U.1.ι ≫ f) ∧
      LocallyOfFinitePresentation (I.subschemeι ≫ U.1.ι ≫ f) ∧
      ∀ (S' : Scheme.{u}) (g : S' ⟶ S),
        IsRegularImmersion (pullback.snd I.subschemeι (pullback.fst (U.1.ι ≫ f) g)) := by
  obtain ⟨U, hxU, a, hUf, ha⟩ := exists_affineOpen_lifts_of_isFlatAt f x h hflat
  have : IsAffine U.1.toScheme := U.2
  have hr := isRegular_fiber_comp_of_isOpenImmersion U.1.ι f (⟨x, hxU⟩ : U.1.toScheme) h hregular
  obtain ⟨hyT, O, hyO, hrel, hreg⟩ := exists_open_relativeQuasiRegular_ofIdealTop
    (U.1.ι ≫ f) (⟨x, hxU⟩ : U.1.toScheme) a (by simpa only [← ha] using hr)
  obtain ⟨V, hV, hxV, hVO⟩ := exists_isAffineOpen_mem_and_subset
    (U := U.1.ι ''ᵁ O) (x := x) ⟨⟨x, hxU⟩, hyO, rfl⟩
  have : IsAffine V.toScheme := hV
  have hVU : V ≤ U.1 := fun t ht ↦ have ⟨z, _, hz⟩ := hVO ht; hz ▸ z.2
  let j := X.homOfLE hVU
  have hj (z : V) : (j z).1 = z.1 := X.homOfLE_apply hVU z
  have hjO : Set.range j ⊆ O := by
    rintro _ ⟨z, rfl⟩
    obtain ⟨w, hw, hwz⟩ := hVO z.2
    exact (Subtype.ext (hwz.trans (hj z).symm) : w = j z) ▸ hw
  have hjx : j ⟨x, hxV⟩ = ⟨x, hxU⟩ := Subtype.ext (hj _)
  obtain ⟨hregV, hflatV⟩ := isRegularImmersion_and_flat_ofIdealTop_comp _ j a hjO hreg hrel.1
  rw [← Category.assoc j, X.homOfLE_ι] at hflatV
  have : Flat (V.ι ≫ f) := by
    rw [← X.homOfLE_ι hVU, Category.assoc]
    infer_instance
  have := locallyOfFinitePresentation_subschemeι_ofIdealTop_ofList (List.ofFn (j.appTop.hom ∘ a))
  refine ⟨⟨V, hV⟩, hxV, j.appTop.hom ∘ a, fun t ↦ germ_comp_of_lift_of_eq U.1.ι j V.ι
    (X.homOfLE_ι hVU) ⟨x, hxV⟩ hjx rfl (h t) (a t) (ha t), ?_, hregV, hflatV, inferInstance,
    fun S' g ↦ isRegularImmersion_pullback_snd_of_isRelativeQuasiRegular (V.ι ≫ f) _
      ⟨hflatV, isQuasiRegularImmersion_of_isRegularImmersion _ hregV⟩ g⟩
  rw [← comap_ofIdealTop_ofList_ofFn, Scheme.IdealSheafData.support_comap]
  exact (congrArg (· ∈ _) hjx).mpr hyT

end DCAG.AlgebraicGeometry
