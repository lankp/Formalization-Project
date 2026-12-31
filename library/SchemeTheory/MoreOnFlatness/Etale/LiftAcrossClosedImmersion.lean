/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Etale/LiftAcrossClosedImmersion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Preliminaries.CommutativeAlgebra.Etale.Lifting
public import Preliminaries.Tags.StacksAttribute

/-!
# Lifting étale morphisms across a closed immersion

Let $i : Z → X$ be a closed immersion. If $X$ is affine, then an étale morphism $Z' → Z$ with $Z'$
affine is the base change of an étale morphism $X' → X$ with $X'$ affine. In general, an étale
scheme over $Z$ has an open cover by base changes of étale schemes over $X$.

## Main results

* `DCAG.Etale.exists_etale_lift_of_isClosedImmersion`: the affine case
* `DCAG.Etale.exists_etale_openCover_isomorphic_pullback_of_isClosedImmersion`: the general case

## References

* [Stacks Project, Tag 057R](https://stacks.math.columbia.edu/tag/057R)
* [Stacks Project, Tag 04FW](https://stacks.math.columbia.edu/tag/04FW)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

open scoped AlgebraicGeometry TensorProduct

universe u v

namespace DCAG.Etale

/-- Let `R → S` be surjective with kernel `I` and let `ψ : C → T` be a surjective homomorphism of
`R`-algebras with kernel `I C`. Then `S ⊗[R] C` is isomorphic to `T` over `S`. -/
theorem exists_ringEquiv_tensorProduct_of_ker_eq_map {R S C T : Type*} [CommRing R]
    [CommRing S] [CommRing C] [CommRing T] [Algebra R S] [Algebra R C] [Algebra R T]
    [Algebra S T] [IsScalarTower R S T] (hRS : Function.Surjective (algebraMap R S))
    (ψ : C →ₐ[R] T) (hψ : Function.Surjective ψ)
    (hker : RingHom.ker (ψ : C →+* T) = (RingHom.ker (algebraMap R S)).map (algebraMap R C)) :
    ∃ e : S ⊗[R] C ≃+* T,
      e.toRingHom.comp Algebra.TensorProduct.includeLeftRingHom = algebraMap S T := by
  let g : S ⊗[R] C →ₐ[R] T := Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom R S T) ψ
  have hg (c : C) : g (1 ⊗ₜ c) = ψ c := by simp [g]
  have hinj : Function.Injective g := (injective_iff_map_eq_zero g).mpr fun x hx ↦ by
    obtain ⟨c, rfl⟩ := Algebra.TensorProduct.includeRight_surjective C hRS x
    have hc : c ∈ (RingHom.ker (algebraMap R S)).map (algebraMap R C) := hker ▸ (hg c).symm.trans hx
    refine Ideal.map_le_iff_le_comap (K := RingHom.ker
      (Algebra.TensorProduct.includeRight : C →ₐ[R] S ⊗[R] C)).mpr (fun r hr ↦ ?_) hc
    rw [Ideal.mem_comap, RingHom.mem_ker, AlgHom.commutes, IsScalarTower.algebraMap_apply R S,
      (RingHom.mem_ker.mp hr), map_zero]
  exact ⟨RingEquiv.ofBijective g ⟨hinj, fun t ↦ (hψ t).elim fun c hc ↦ ⟨1 ⊗ₜ c, (hg c).trans hc⟩⟩,
    RingHom.ext (Algebra.TensorProduct.productMap_left_apply (IsScalarTower.toAlgHom R S T) ψ)⟩

/-- If `S ⊗[R] C` is isomorphic to `T` over `S`, then `Spec T` is isomorphic to
`Spec S ×_{Spec R} Spec C` over `Spec S`. -/
theorem exists_iso_pullback_spec_of_ringEquiv {R S C T : Type u} [CommRing R] [CommRing S]
    [CommRing C] [CommRing T] [Algebra R S] [Algebra R C] [Algebra S T]
    (e : S ⊗[R] C ≃+* T)
    (he : e.toRingHom.comp Algebra.TensorProduct.includeLeftRingHom = algebraMap S T) :
    ∃ e' : AlgebraicGeometry.Spec (.of T) ≅ pullback
        (AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap R S)))
        (AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap R C))),
      e'.hom ≫ pullback.fst _ _ =
        AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap S T)) := by
  refine ⟨AlgebraicGeometry.Scheme.Spec.mapIso e.toCommRingCatIso.op ≪≫
    (AlgebraicGeometry.pullbackSpecIso R S C).symm, ?_⟩
  dsimp
  rw [Category.assoc, AlgebraicGeometry.pullbackSpecIso_inv_fst,
    ← AlgebraicGeometry.Spec.map_comp]
  congr 1
  exact CommRingCat.hom_ext he

open AlgebraicGeometry in
/-- Let `R → S` be surjective and let `S → T` be étale. Then `Spec T → Spec S` is the base change of
an étale morphism `Y → Spec R` with `Y` affine. -/
private theorem exists_etale_lift_spec {R S T : CommRingCat.{u}} (φ : R ⟶ S) (ψ₀ : S ⟶ T)
    (hφ : Function.Surjective φ.hom) (hψ₀ : ψ₀.hom.Etale) :
    ∃ (Y : Scheme.{u}) (q : Y ⟶ Spec R), IsAffine Y ∧ Etale q ∧
      ∃ e : Spec T ≅ pullback (Spec.map φ) q,
        e.hom ≫ pullback.fst (Spec.map φ) q = Spec.map ψ₀ := by
  let : Algebra R S := φ.hom.toAlgebra
  let : Algebra S T := ψ₀.hom.toAlgebra
  let : Algebra R T := (ψ₀.hom.comp φ.hom).toAlgebra
  have : Algebra.Etale S T := hψ₀
  have : IsScalarTower R S T := .of_algebraMap_eq' rfl
  obtain ⟨C, hC, hRC, hCE, ψ, hψ, hker⟩ := exists_etale_surjective_ker_eq_map R S T hφ
  obtain ⟨e, he⟩ := exists_ringEquiv_tensorProduct_of_ker_eq_map hφ ψ hψ hker
  exact ⟨Spec (.of C), Spec.map (CommRingCat.ofHom (algebraMap R C)), inferInstance,
    (HasRingHomProperty.Spec_iff (P := @Etale)).mpr
      ((RingHom.etale_algebraMap (R := R) (S := C)).2 hCE),
    exists_iso_pullback_spec_of_ringEquiv e he⟩

/-- Let `Z → X` be a closed immersion of affine schemes and let `Z' → Z` be étale with `Z'` affine.
Then `Z' → Z` is the base change of an étale morphism `X' → X` with `X'` affine. -/
@[stacks 057R]
theorem exists_etale_lift_of_isClosedImmersion
    {Z X Z' : AlgebraicGeometry.Scheme.{u}} (i : Z ⟶ X) (p : Z' ⟶ Z)
    [AlgebraicGeometry.IsAffine Z] [AlgebraicGeometry.IsAffine X]
    [AlgebraicGeometry.IsAffine Z'] [AlgebraicGeometry.IsClosedImmersion i]
    [AlgebraicGeometry.Etale p] :
    ∃ (X' : AlgebraicGeometry.Scheme.{u}) (f : X' ⟶ X),
      AlgebraicGeometry.IsAffine X' ∧ AlgebraicGeometry.Etale f ∧
        ∃ e : Z' ≅ pullback i f, e.hom ≫ pullback.fst i f = p := by
  obtain ⟨Y, q, hY, hq, e, he⟩ := exists_etale_lift_spec i.appTop p.appTop
    (AlgebraicGeometry.IsClosedImmersion.isAffine_surjective_of_isAffine i).2
    ((AlgebraicGeometry.HasRingHomProperty.iff_of_isAffine
      (P := @AlgebraicGeometry.Etale)).mp ‹AlgebraicGeometry.Etale p›)
  let i₀ := AlgebraicGeometry.Spec.map i.appTop
  let f : Y ⟶ X := q ≫ X.isoSpec.inv
  let m := pullback.map i f i₀ q Z.isoSpec.hom (𝟙 _) X.isoSpec.hom
    (AlgebraicGeometry.Scheme.isoSpec_hom_naturality i).symm (by simp [f])
  have : IsIso m := pullback.map_isIso i f i₀ q Z.isoSpec.hom (𝟙 _) X.isoSpec.hom _ _
  have hm : inv m ≫ pullback.fst i f = pullback.fst i₀ q ≫ Z.isoSpec.inv := by
    rw [IsIso.inv_comp_eq, ← Category.assoc]
    dsimp only [m, pullback.map]
    rw [pullback.lift_fst, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  refine ⟨Y, f, hY, inferInstance, Z'.isoSpec ≪≫ e ≪≫ (asIso m).symm, ?_⟩
  have he' : e.hom ≫ pullback.fst i₀ q = AlgebraicGeometry.Spec.map p.appTop := he
  simp only [Iso.trans_hom, Iso.symm_hom, asIso_inv, Category.assoc, hm, reassoc_of% he']
  rw [AlgebraicGeometry.Scheme.isoSpec_hom_naturality_assoc, Iso.hom_inv_id, Category.comp_id]

open AlgebraicGeometry in
/-- Let `i : Z ⟶ X` be a closed immersion, let `o : U ⟶ X` be an open immersion with `U` affine and
let `W` be affine and étale over `U ×_X Z`. Then `W` is over `Z` the base change of an étale scheme
over `X`. -/
theorem exists_etale_iso_pullback_of_isOpenImmersion {X Z U W : Scheme.{u}} (i : Z ⟶ X)
    [IsClosedImmersion i] (o : U ⟶ X) [IsOpenImmersion o] [IsAffine U] [IsAffine W]
    (q : W ⟶ pullback o i) [Etale q] :
    ∃ (Y : Scheme.{u}) (g : Y ⟶ X), Etale g ∧
      ∃ e : W ≅ pullback g i, e.hom ≫ pullback.snd g i = q ≫ pullback.snd o i := by
  obtain ⟨Y, g, -, hg, e₀, he₀⟩ := exists_etale_lift_of_isClosedImmersion (pullback.fst o i) q
  refine ⟨Y, g ≫ o, inferInstance,
    e₀ ≪≫ pullbackSymmetry _ g ≪≫ pullbackRightPullbackFstIso o i g, ?_⟩
  simp only [Iso.trans_hom, Category.assoc, pullbackRightPullbackFstIso_hom_snd]
  rw [← Category.assoc (pullbackSymmetry _ g).hom, pullbackSymmetry_hom_comp_snd,
    ← Category.assoc, he₀]

open AlgebraicGeometry in
/-- Let `i : Z ⟶ X` be a closed immersion and let `V` be étale over `Z`. Every point of `V` has an
open neighbourhood that is over `Z` the base change of an étale scheme over `X`. -/
private theorem exists_opens_etale_iso_pullback {X Z V : Scheme.{u}} (i : Z ⟶ X)
    [IsClosedImmersion i] (p : V ⟶ Z) [Etale p] (v : V) :
    ∃ O : V.Opens, v ∈ O ∧ ∃ (Y : Scheme.{u}) (g : Y ⟶ X), Etale g ∧
      ∃ e : O.toScheme ≅ pullback g i, e.hom ≫ pullback.snd g i = O.ι ≫ p := by
  obtain ⟨(U : X.Opens), hU, hvU, -⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp
    X.isBasis_affineOpens
    (show (p ≫ i) v ∈ (⊤ : X.Opens) from trivial)
  obtain ⟨(O : V.Opens), hO, hvO, hOU⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp
    V.isBasis_affineOpens
    (show v ∈ (p ≫ i) ⁻¹ᵁ U from hvU)
  have : IsAffine U := hU
  have : IsAffine O := hO
  let q : O.toScheme ⟶ pullback U.ι i :=
    pullback.lift ((p ≫ i).resLE U O hOU) (O.ι ≫ p) (by simp)
  have hq : q ≫ pullback.snd U.ι i = O.ι ≫ p := pullback.lift_snd _ _ _
  have : Etale (q ≫ pullback.snd U.ι i) := hq ▸ inferInstance
  have : Etale q := .of_comp q (pullback.snd U.ι i)
  obtain ⟨Y, g, hg, e, he⟩ := exists_etale_iso_pullback_of_isOpenImmersion i U.ι q
  exact ⟨O, hvO, Y, g, hg, e, he.trans hq⟩

open AlgebraicGeometry in
/-- Let `i : Z ⟶ X` be a closed immersion and let `V` be étale over `Z`. Then `V` has an open cover
whose members are over `Z` base changes of étale schemes over `X`. -/
@[stacks 04FW]
theorem exists_etale_openCover_isomorphic_pullback_of_isClosedImmersion
    {X Z V : AlgebraicGeometry.Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]
    (p : V ⟶ Z) [Etale p] :
    ∃ (W : Scheme.OpenCover.{max u v, u} V)
      (U : W.I₀ → AlgebraicGeometry.Scheme.{u}) (f : ∀ j, U j ⟶ X),
      (∀ j, Etale (f j)) ∧
        ∀ j, ∃ e : W.X j ≅ pullback (f j) i,
          e.hom ≫ pullback.snd (f j) i = W.f j ≫ p := by
  choose O hO Y g hg e he using exists_opens_etale_iso_pullback i p
  let W : Scheme.OpenCover.{max u v, u} V :=
    { I₀ := ULift.{v} V
      X := fun j ↦ (O j.down).toScheme
      f := fun j ↦ (O j.down).ι
      mem₀ := by
        rw [Scheme.presieve₀_mem_precoverage_iff]
        exact ⟨fun x ↦ ⟨⟨x⟩, ⟨x, hO x⟩, rfl⟩, fun j ↦ inferInstance⟩ }
  exact ⟨W, fun j ↦ Y j.down, fun j ↦ g j.down, fun j ↦ hg j.down, fun j ↦ ⟨e j.down, he j.down⟩⟩

end DCAG.Etale

end
