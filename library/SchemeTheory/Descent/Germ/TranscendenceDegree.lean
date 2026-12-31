/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/Germ/TranscendenceDegree.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.Descent.EtaleLocal.Fiber
public import SchemeTheory.Descent.Germ.Local

/-!
# The transcendence degree of the residue fields of a morphism of germs

## Main definitions

* `AlgebraicGeometry.MorphismOfGerms.HasResidueFieldTranscendenceDegree`: the extension of the
  residue fields at the distinguished points has transcendence degree `r`.

## Main results

* `AlgebraicGeometry.MorphismOfGerms.hasResidueFieldTranscendenceDegree_unique`: there is at most
  one such `r`.
* `AlgebraicGeometry.MorphismOfGerms.residueFieldTranscendenceDegree_isEtaleLocalOnSourceAndTarget`:
  this property is étale local on the source and the target.

## References

* [Stacks Project, Tag 04NK](https://stacks.math.columbia.edu/tag/04NK)
-/

@[expose] public section

namespace AlgebraicGeometry.MorphismOfGerms

open AlgebraicGeometry CategoryTheory

universe u

/-- The extension of the residue fields at the distinguished points of a morphism of germs has
transcendence degree `r`, where `⊤` stands for every infinite degree. -/
abbrev HasResidueFieldTranscendenceDegree (r : ℕ∞)
    {X S : GermOfScheme.{u}} (f : MorphismOfGerms X S) : Prop :=
  ∃ g : MorphismOfGerms.Representative X S,
    MorphismOfGerms.mk g = f ∧
      (let x : g.source.toScheme := ⟨X.point, g.mem_source⟩
       letI := ((S.scheme.residueFieldCongr g.map_point).inv ≫
         g.hom.residueFieldMap x).hom.toAlgebra
       Cardinal.toENat
         (Algebra.trdeg (S.scheme.residueField S.point)
           (g.source.toScheme.residueField x)) = r)

/-- In a commutative square of field extensions with `K'` algebraic over `K` and `L'` algebraic over
`L`, the transcendence degrees of `L` over `K` and of `L'` over `K'` are equal. -/
private theorem trdeg_eq_of_algebraic_square
    {K K' L L' : Type u} [Field K] [Field K'] [Field L] [Field L']
    (f : K →+* L) (f' : K' →+* L') (i : K →+* K') (j : L →+* L')
    (hsq : f'.comp i = j.comp f)
    (hi : letI : Algebra K K' := i.toAlgebra; Algebra.IsAlgebraic K K')
    (hj : letI : Algebra L L' := j.toAlgebra; Algebra.IsAlgebraic L L') :
    letI : Algebra K L := f.toAlgebra
    letI : Algebra K' L' := f'.toAlgebra
    Algebra.trdeg K L = Algebra.trdeg K' L' := by
  let : Algebra K L := f.toAlgebra
  let : Algebra K K' := i.toAlgebra
  let : Algebra K' L' := f'.toAlgebra
  let : Algebra L L' := j.toAlgebra
  let : Algebra K L' := (j.comp f).toAlgebra
  let : IsScalarTower K L L' := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower K K' L' := IsScalarTower.of_algebraMap_eq' (by
    ext x
    exact congrArg (fun φ : K →+* L' ↦ φ x) hsq.symm)
  have hleft := trdeg_add_eq K L (A := L')
  have hright := trdeg_add_eq K K' (A := L')
  let : Algebra.IsAlgebraic L L' := hj
  let : Algebra.IsAlgebraic K K' := hi
  have hzeroL : Algebra.trdeg L L' = 0 := trdeg_eq_zero
  have hzeroK : Algebra.trdeg K K' = 0 := trdeg_eq_zero
  rw [hzeroL, add_zero] at hleft
  rw [hzeroK, zero_add] at hright
  exact hleft.trans hright.symm

/-- The homomorphism of residue fields of `f` at `x`, from the residue field at `y = f x`. -/
private noncomputable def residueFieldMapOfEq {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X) (y : Y)
    (h : f x = y) : Y.residueField y →+* X.residueField x :=
  ((Y.residueFieldCongr h).inv ≫ f.residueFieldMap x).hom

private theorem residueFieldMapOfEq_comp {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (x : X)
    (y : Y) (z : Z) (h₁ : f x = y) (h₂ : g y = z) :
    residueFieldMapOfEq (f ≫ g) x z (by simp [h₁, h₂]) =
      (residueFieldMapOfEq f x y h₁).comp (residueFieldMapOfEq g y z h₂) := by
  subst h₁ h₂
  ext a
  simp [residueFieldMapOfEq, Scheme.residueFieldMap_comp]

private theorem residueFieldMapOfEq_congr {X Y : Scheme.{u}} {f g : X ⟶ Y} (hfg : f = g)
    (x : X) (y : Y) (hf : f x = y) (hg : g x = y) :
    residueFieldMapOfEq f x y hf = residueFieldMapOfEq g x y hg := by
  subst g
  rfl

private theorem residueFieldMapOfEq_bijective {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f]
    (x : X) (y : Y) (h : f x = y) : Function.Bijective (residueFieldMapOfEq f x y h) :=
  ConcreteCategory.bijective_of_isIso ((Y.residueFieldCongr h).inv ≫ f.residueFieldMap x)

/-- The residue fields at the point of a germ and at this point of a neighbourhood are
isomorphic. -/
private noncomputable def sourceResidueFieldEquiv {X Y : GermOfScheme.{u}}
    (f : Representative X Y) : X.scheme.residueField X.point ≃+*
      f.source.toScheme.residueField ⟨X.point, f.mem_source⟩ :=
  RingEquiv.ofBijective _
    (residueFieldMapOfEq_bijective f.source.ι ⟨X.point, f.mem_source⟩ X.point rfl)

/-- The homomorphism of residue fields at the distinguished points of a representative. -/
private noncomputable def representativeResidueFieldMap {X Y : GermOfScheme.{u}}
    (f : Representative X Y) :
    Y.scheme.residueField Y.point →+* X.scheme.residueField X.point :=
  (sourceResidueFieldEquiv f).symm.toRingHom.comp
    (residueFieldMapOfEq f.hom ⟨X.point, f.mem_source⟩ Y.point f.map_point)

/-- The homomorphism of a representative is determined on every scheme over its neighbourhood. -/
private theorem comp_representativeResidueFieldMap {X Y : GermOfScheme.{u}}
    (f : Representative X Y) {T : Scheme.{u}} (k : T ⟶ f.source.toScheme) (t : T)
    (ht : k t = ⟨X.point, f.mem_source⟩) (j : T ⟶ X.scheme) (hj : k ≫ f.source.ι = j) :
    (residueFieldMapOfEq j t X.point (by rw [← hj, Scheme.Hom.comp_apply, ht]; rfl)).comp
        (representativeResidueFieldMap f) =
      residueFieldMapOfEq (k ≫ f.hom) t Y.point
        (by rw [Scheme.Hom.comp_apply, ht, f.map_point]) := by
  subst hj
  rw [residueFieldMapOfEq_comp k f.hom t _ _ ht f.map_point]
  refine (congrArg (RingHom.comp · _)
    (residueFieldMapOfEq_comp k f.source.ι t _ X.point ht rfl)).trans ?_
  rw [RingHom.comp_assoc]
  congr 1
  exact RingHom.ext fun z ↦ (sourceResidueFieldEquiv f).apply_symm_apply _

private theorem representativeResidueFieldMap_isAlgebraic_of_etale {X Y : GermOfScheme.{u}}
    (f : Representative X Y) [Etale f.hom] :
    letI := (representativeResidueFieldMap f).toAlgebra
    Algebra.IsAlgebraic (Y.scheme.residueField Y.point) (X.scheme.residueField X.point) := by
  let x : f.source.toScheme := ⟨X.point, f.mem_source⟩
  let : Algebra (Y.scheme.residueField Y.point) (X.scheme.residueField X.point) :=
    (representativeResidueFieldMap f).toAlgebra
  let : Algebra (Y.scheme.residueField (f.hom x)) (f.source.toScheme.residueField x) :=
    (f.hom.residueFieldMap x).hom.toAlgebra
  have : Module.Finite (Y.scheme.residueField (f.hom x)) (f.source.toScheme.residueField x) :=
    finite_residueField_of_etale_fibers f.hom (fun _ ↦ inferInstance) x
  refine Algebra.IsAlgebraic.of_ringHom_of_comp_eq
    (Y.scheme.residueFieldCongr f.map_point).inv.hom (sourceResidueFieldEquiv f).toRingHom
    (ConcreteCategory.bijective_of_isIso (Y.scheme.residueFieldCongr f.map_point).inv).2
    (sourceResidueFieldEquiv f).injective ?_
  exact RingHom.ext fun z ↦ ((sourceResidueFieldEquiv f).apply_symm_apply _).symm

private theorem trdeg_source_open_eq_ambient {X Y : GermOfScheme.{u}} (f : Representative X Y) :
    let x : f.source.toScheme := ⟨X.point, f.mem_source⟩
    letI := ((Y.scheme.residueFieldCongr f.map_point).inv ≫
      f.hom.residueFieldMap x).hom.toAlgebra
    letI := (representativeResidueFieldMap f).toAlgebra
    Algebra.trdeg (Y.scheme.residueField Y.point) (f.source.toScheme.residueField x) =
      Algebra.trdeg (Y.scheme.residueField Y.point) (X.scheme.residueField X.point) := by
  let x : f.source.toScheme := ⟨X.point, f.mem_source⟩
  let : Algebra (Y.scheme.residueField Y.point) (f.source.toScheme.residueField x) :=
    ((Y.scheme.residueFieldCongr f.map_point).inv ≫ f.hom.residueFieldMap x).hom.toAlgebra
  let : Algebra (Y.scheme.residueField Y.point) (X.scheme.residueField X.point) :=
    (representativeResidueFieldMap f).toAlgebra
  let e : f.source.toScheme.residueField x ≃ₐ[Y.scheme.residueField Y.point]
      X.scheme.residueField X.point :=
    { toRingEquiv := (sourceResidueFieldEquiv f).symm
      commutes' _ := rfl }
  exact e.trdeg_eq

private theorem representativeResidueFieldMap_compRepresentative {X Y Z : GermOfScheme.{u}}
    (f : Representative X Y) (g : Representative Y Z) :
    representativeResidueFieldMap (compRepresentative f g) =
      (representativeResidueFieldMap f).comp (representativeResidueFieldMap g) := by
  let c := compRepresentative f g
  let x : c.source.toScheme := ⟨X.point, c.mem_source⟩
  let k := X.scheme.homOfLE (f.source.ι_image_le (f.hom ⁻¹ᵁ g.source))
  let r := (f.source.ι.isoImage (f.hom ⁻¹ᵁ g.source)).inv ≫ f.hom ∣_ g.source
  have hk : k x = ⟨X.point, f.mem_source⟩ := Subtype.ext (Scheme.homOfLE_apply _ _)
  have hr : r ≫ g.source.ι = k ≫ f.hom := by
    simp only [r, k, Category.assoc, morphismRestrict_ι, ← Scheme.Opens.isoImage_ι_inv_ι]
  have hr' : r x = ⟨Y.point, g.mem_source⟩ := Subtype.ext <| by
    change (r ≫ g.source.ι) x = Y.point
    rw [hr]
    exact (congrArg f.hom hk).trans f.map_point
  rw [← RingHom.cancel_left (residueFieldMapOfEq c.source.ι x X.point rfl).injective,
    ← RingHom.comp_assoc, comp_representativeResidueFieldMap c (𝟙 _) x rfl _ (Category.id_comp _)]
  refine Eq.trans ?_ (congrArg (RingHom.comp · _)
    (comp_representativeResidueFieldMap f k x hk c.source.ι (Scheme.homOfLE_ι ..)).symm)
  refine Eq.trans ?_ (comp_representativeResidueFieldMap g r x hr' _ hr).symm
  exact residueFieldMapOfEq_congr (by simp [c, r, compRepresentative]) x _ _ _

private theorem representativeResidueFieldMap_eq_of_agreeNear {X Y : GermOfScheme.{u}}
    {f g : Representative X Y} (h : f.AgreeNear g) :
    representativeResidueFieldMap f = representativeResidueFieldMap g := by
  obtain ⟨W, hxW, hWf, hWg, hhom⟩ := h
  let x : W.toScheme := ⟨X.point, hxW⟩
  have hf := comp_representativeResidueFieldMap f (X.scheme.homOfLE hWf) x
    (Subtype.ext (Scheme.homOfLE_apply _ _)) W.ι (Scheme.homOfLE_ι ..)
  have hg := comp_representativeResidueFieldMap g (X.scheme.homOfLE hWg) x
    (Subtype.ext (Scheme.homOfLE_apply _ _)) W.ι (Scheme.homOfLE_ι ..)
  refine (RingHom.cancel_left (residueFieldMapOfEq W.ι x X.point rfl).injective).mp ?_
  exact hf.trans ((residueFieldMapOfEq_congr hhom _ _ _ _).trans hg.symm)

/-- The transcendence degree of the residue fields at the distinguished points of a
representative. -/
private noncomputable def representativeAmbientTrdeg
    {X Y : GermOfScheme.{u}} (f : Representative X Y) : Cardinal :=
  letI : Algebra (Y.scheme.residueField Y.point) (X.scheme.residueField X.point) :=
    (representativeResidueFieldMap f).toAlgebra
  Algebra.trdeg (Y.scheme.residueField Y.point) (X.scheme.residueField X.point)

private theorem hasResidueFieldTranscendenceDegree_mk_iff
    (r : ℕ∞) {X Y : GermOfScheme.{u}}
    (f : Representative X Y) :
    HasResidueFieldTranscendenceDegree r (MorphismOfGerms.mk f) ↔
      Cardinal.toENat (representativeAmbientTrdeg f) = r := by
  constructor
  · rintro ⟨g, hg, hdeg⟩
    rw [representativeAmbientTrdeg,
      ← representativeResidueFieldMap_eq_of_agreeNear (mk_eq_mk_iff.mp hg)]
    exact (congrArg Cardinal.toENat (trdeg_source_open_eq_ambient g)).symm.trans hdeg
  · exact fun hdeg ↦
      ⟨f, rfl, (congrArg Cardinal.toENat (trdeg_source_open_eq_ambient f)).trans hdeg⟩

/-- A morphism of germs has at most one transcendence degree in `ℕ∞`. -/
theorem hasResidueFieldTranscendenceDegree_unique {r₁ r₂ : ℕ∞}
    {X Y : GermOfScheme.{u}} {f : MorphismOfGerms X Y}
    (h₁ : HasResidueFieldTranscendenceDegree r₁ f)
    (h₂ : HasResidueFieldTranscendenceDegree r₂ f) : r₁ = r₂ := by
  obtain ⟨g, rfl⟩ := MorphismOfGerms.exists_rep f
  exact ((hasResidueFieldTranscendenceDegree_mk_iff r₁ g).mp h₁).symm.trans
    ((hasResidueFieldTranscendenceDegree_mk_iff r₂ g).mp h₂)

/-- The transcendence degree of the residue fields of a morphism of germs is étale local on the
source and the target. -/
@[stacks 04NK]
theorem residueFieldTranscendenceDegree_isEtaleLocalOnSourceAndTarget
    (r : ℕ∞) :
    IsEtaleLocalOnSourceAndTarget
      (@HasResidueFieldTranscendenceDegree.{u} r) := by
  refine ⟨?_⟩
  intro U' U V' V a b h' h ha hb hsq
  obtain ⟨fh', hfh'⟩ := MorphismOfGerms.exists_rep h'
  obtain ⟨fh, hfh⟩ := MorphismOfGerms.exists_rep h
  obtain ⟨ea, hea, heta⟩ := ha
  obtain ⟨eb, heb, hteb⟩ := hb
  have hmk : MorphismOfGerms.mk (compRepresentative fh' eb) =
      MorphismOfGerms.mk (compRepresentative ea fh) := by
    rwa [← comp_mk, ← comp_mk, hfh', heb, hea, hfh]
  have hsquare :
      (representativeResidueFieldMap fh').comp (representativeResidueFieldMap eb) =
      (representativeResidueFieldMap ea).comp (representativeResidueFieldMap fh) := by
    rw [← representativeResidueFieldMap_compRepresentative,
      ← representativeResidueFieldMap_compRepresentative]
    exact representativeResidueFieldMap_eq_of_agreeNear (MorphismOfGerms.mk_eq_mk_iff.mp hmk)
  have : Etale eb.hom := hteb
  have : Etale ea.hom := heta
  have hi := representativeResidueFieldMap_isAlgebraic_of_etale eb
  have hj := representativeResidueFieldMap_isAlgebraic_of_etale ea
  have htr := trdeg_eq_of_algebraic_square
    (representativeResidueFieldMap fh) (representativeResidueFieldMap fh')
    (representativeResidueFieldMap eb) (representativeResidueFieldMap ea)
    hsquare hi hj
  rw [← hfh, ← hfh', hasResidueFieldTranscendenceDegree_mk_iff,
    hasResidueFieldTranscendenceDegree_mk_iff]
  have htr' : Cardinal.toENat (representativeAmbientTrdeg fh) =
      Cardinal.toENat (representativeAmbientTrdeg fh') := by
    simpa [representativeAmbientTrdeg] using congrArg Cardinal.toENat htr
  rw [htr']

end AlgebraicGeometry.MorphismOfGerms
