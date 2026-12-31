/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Picard/HilbertFunctorZariskiGluing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, texts.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.IdealSheafZariskiGluing
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFreeRank.LocalAtTarget
public import SchemeTheory.PicardSchemesOfCurves.HilbertFunctor.FlatCover

/-!
# The Hilbert functor is a Zariski sheaf

Let $X$ be a scheme over $S$ and $d$ a natural number.

## Main results

* `DCAG.Hilbert.HilbertFamily.exists_baseChange_eq_of_isOpenImmersion`: Hilbert families on an open
  covering that agree on the overlaps glue.
* `DCAG.Hilbert.isSheaf_hilbertFunctorOfRank`: the Hilbert functor is a sheaf for the Zariski
  topology.

## References

* [Stacks Project, Tag 0B95](https://stacks.math.columbia.edu/tag/0B95)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- A property of morphisms that is local on the target holds for `f` if it holds for the base
change of `f` along each member of a jointly surjective family of open immersions. -/
theorem IsZariskiLocalAtTarget.of_forall_isPullback
    {P : MorphismProperty Scheme.{u}} [IsZariskiLocalAtTarget P] {X Y : Scheme.{u}}
    (f : X ⟶ Y) {ι : Type*} {U X' : ι → Scheme.{u}} (g : ∀ i, U i ⟶ Y)
    [∀ i, IsOpenImmersion (g i)] (hg : ∀ y : Y, ∃ i, ∃ u : U i, g i u = y)
    (fst : ∀ i, X' i ⟶ X) (f' : ∀ i, X' i ⟶ U i) (h : ∀ i, IsPullback (fst i) (f' i) f (g i))
    (H : ∀ i, P (f' i)) : P f := by
  refine of_forall_exists_morphismRestrict fun y ↦ ?_
  obtain ⟨i, u, rfl⟩ := hg y
  refine ⟨(g i).opensRange, ⟨u, rfl⟩, ?_⟩
  refine (P.arrow_mk_iso_iff (morphismRestrictOpensRange f (g i))).mpr ?_
  rw [← (h i).isoPullback_inv_snd]
  exact (P.cancel_left_of_respectsIso _ _).mpr (H i)

end AlgebraicGeometry

namespace DCAG.Hilbert

variable {S : Scheme.{u}} (X : Over S) {d : ℕ}

/-- The base change `X ×_S T' ⟶ X ×_S T` of an open immersion `T' ⟶ T` is an open immersion. -/
instance isOpenImmersion_familyBaseChangeMap {T' T : Over S} (g : T' ⟶ T)
    [IsOpenImmersion g.left] : IsOpenImmersion (familyBaseChangeMap X g) :=
  MorphismProperty.of_isPullback (isPullback_familyBaseChangeMap X g).flip inferInstance

/-- If the schemes `U i` cover `T`, then the schemes `X ×_S U i` cover `X ×_S T`. -/
theorem familyBaseChangeMap_jointlySurjective {T : Over S} {ι : Type*} {U : ι → Over S}
    (g : ∀ i, U i ⟶ T) (hg : ∀ t : T.left, ∃ i, ∃ u : (U i).left, (g i).left u = t)
    (w : ((Over.pullback T.hom).obj X).left) :
    ∃ i, ∃ v : ((Over.pullback (U i).hom).obj X).left, familyBaseChangeMap X (g i) v = w := by
  obtain ⟨i, y, hy⟩ := hg (((Over.pullback T.hom).obj X).hom w)
  exact ⟨i, Scheme.exists_fst_eq_of_isPullback (isPullback_familyBaseChangeMap X (g i)) w y hy.symm⟩

/-- **Two Hilbert families over `T` are equal if their restrictions to the members of an open
covering of `T` are.** -/
theorem HilbertFamily.eq_of_baseChange_eq_of_isOpenImmersion {T : Over S} {ι : Type*}
    {U : ι → Over S} (g : ∀ i, U i ⟶ T) [∀ i, IsOpenImmersion (g i).left]
    (hg : ∀ t : T.left, ∃ i, ∃ u : (U i).left, (g i).left u = t)
    {Z W : HilbertFamily X T d} (h : ∀ i, baseChange X (g i) Z = baseChange X (g i) W) :
    Z = W :=
  hilbertFamily_ext_of_baseChange_eq X g (fun _ ↦ inferInstance) hg h

/-- The fibre product of `X ×_S U₁` and `X ×_S U₂` over `X ×_S T` maps to `X ×_S W` for a scheme `W`
over `U₁` and `U₂`, compatibly with the projections. -/
private theorem exists_fac_pullback {T : Over S} {U₁ U₂ : Over S} (g₁ : U₁ ⟶ T)
    (g₂ : U₂ ⟶ T) :
    ∃ (W : Over S) (a : W ⟶ U₁) (b : W ⟶ U₂)
      (φ : pullback (familyBaseChangeMap X g₁) (familyBaseChangeMap X g₂) ⟶
        ((Over.pullback W.hom).obj X).left),
      a ≫ g₁ = b ≫ g₂ ∧ φ ≫ familyBaseChangeMap X a = pullback.fst _ _ ∧
        φ ≫ familyBaseChangeMap X b = pullback.snd _ _ := by
  have hc := pullback.condition (f := familyBaseChangeMap X g₁) (g := familyBaseChangeMap X g₂)
  have hfst := congrArg (· ≫ pullback.fst X.hom T.hom) hc
  have hsnd := congrArg (· ≫ pullback.snd X.hom T.hom) hc
  simp only [Category.assoc, familyBaseChangeMap_fst, familyBaseChangeMap_snd] at hfst hsnd
  set a' := pullback.fst (familyBaseChangeMap X g₁) (familyBaseChangeMap X g₂) ≫
    pullback.snd X.hom U₁.hom with ha'
  set b' := pullback.snd (familyBaseChangeMap X g₁) (familyBaseChangeMap X g₂) ≫
    pullback.snd X.hom U₂.hom with hb'
  have hab : a' ≫ g₁.left = b' ≫ g₂.left := by simpa only [ha', hb', Category.assoc] using hsnd
  have hw : b' ≫ U₂.hom = a' ≫ U₁.hom := by
    simpa only [Category.assoc, Over.w] using (congrArg (· ≫ T.hom) hab).symm
  refine ⟨Over.mk (a' ≫ U₁.hom), Over.homMk a' rfl, Over.homMk b' hw,
    pullback.lift (pullback.fst _ _ ≫ pullback.fst X.hom U₁.hom) (𝟙 _)
      (by simp only [Category.assoc, pullback.condition, Category.id_comp, Over.mk_hom, ha']),
    ?_, ?_, ?_⟩
  · ext
    simpa using hab
  · refine pullback.hom_ext ?_ ?_
    · simp only [Category.assoc, familyBaseChangeMap_fst, pullback.lift_fst]
    · simp only [Category.assoc, familyBaseChangeMap_snd, pullback.lift_snd_assoc,
        Category.id_comp, Over.homMk_left, ha']
  · refine pullback.hom_ext ?_ ?_
    · simp only [Category.assoc, familyBaseChangeMap_fst, pullback.lift_fst, hfst]
    · simp only [Category.assoc, familyBaseChangeMap_snd, pullback.lift_snd_assoc,
        Category.id_comp, Over.homMk_left, hb']

/-- **Hilbert families over the members of an open covering of `T` that agree on the overlaps are
the restrictions of a Hilbert family over `T`** [Stacks, Tag 0B95]. -/
theorem HilbertFamily.exists_baseChange_eq_of_isOpenImmersion {T : Over S} {ι : Type*}
    {U : ι → Over S} (g : ∀ i, U i ⟶ T) [∀ i, IsOpenImmersion (g i).left]
    (hg : ∀ t : T.left, ∃ i, ∃ u : (U i).left, (g i).left u = t)
    (Z : ∀ i, HilbertFamily X (U i) d)
    (hZ : ∀ (W : Over S) (i j : ι) (a : W ⟶ U i) (b : W ⟶ U j), a ≫ g i = b ≫ g j →
      baseChange X a (Z i) = baseChange X b (Z j)) :
    ∃ Z' : HilbertFamily X T d, ∀ i, baseChange X (g i) Z' = Z i := by
  obtain ⟨I, hI⟩ := Scheme.IdealSheafData.exists_comap_eq_of_isOpenImmersion
    (fun i ↦ familyBaseChangeMap X (g i)) (familyBaseChangeMap_jointlySurjective X g hg)
    (fun i ↦ (Z i).ideal) fun i j ↦ by
      obtain ⟨W, a, b, φ, hab, ha, hb⟩ := exists_fac_pullback X (g i) (g j)
      rw [← ha, ← hb, Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp,
        ← baseChange_ideal, ← baseChange_ideal, hZ W i j a b hab]
  refine ⟨⟨I, ?_⟩, fun i ↦ HilbertFamily.ext (hI i)⟩
  refine IsZariskiLocalAtTarget.of_forall_isPullback
    (P := DCAG.Morphisms.IsFiniteLocallyFreeOfRank.property d) _ (fun i ↦ (g i).left) hg _ _
    (fun i ↦ isPullback_familyBaseChangeMap_subschemeι X (g i) I) fun i ↦ ?_
  have := (Z i).isFiniteLocallyFreeOfRank
  simp only [DCAG.Morphisms.IsFiniteLocallyFreeOfRank.property_iff]
  rw [hI i]
  infer_instance

/-- **The Hilbert functor is a sheaf for the Zariski topology on the schemes over the base**
[Stacks, Tag 0B95]. -/
theorem isSheaf_hilbertFunctorOfRank (X : Over S) (d : ℕ) :
    Presieve.IsSheaf (Scheme.zariskiTopology.over S) (hilbertFunctorOfRank X d) := by
  intro T R hR x hx
  obtain ⟨𝒰, h𝒰⟩ := Scheme.mem_grothendieckTopology_iff.1
    ((GrothendieckTopology.mem_over_iff _ _).1 hR)
  let g (i : 𝒰.I₀) : Over.mk (𝒰.f i ≫ T.hom) ⟶ T := Over.homMk (𝒰.f i) rfl
  have hg (i : 𝒰.I₀) : R (g i) :=
    (Sieve.overEquiv_iff R (𝒰.f i)).1 (h𝒰 _ _ (Presieve.ofArrows.mk i))
  have : ∀ i, IsOpenImmersion (g i).left := fun i ↦ 𝒰.map_prop i
  obtain ⟨Z, hZ⟩ := HilbertFamily.exists_baseChange_eq_of_isOpenImmersion X g 𝒰.exists_eq
    (fun i ↦ x (g i) (hg i)) fun W i j a b h ↦ hx a b (hg i) (hg j) h
  refine ⟨Z, fun T' a ha ↦ ?_, fun Z' hZ' ↦ ?_⟩
  · let 𝒱 : Scheme.OpenCover T'.left := 𝒰.pullback₁ a.left
    let p (i : 𝒰.I₀) : Over.mk (𝒱.f i ≫ T'.hom) ⟶ T' := Over.homMk (𝒱.f i) rfl
    have : ∀ i, IsOpenImmersion (p i).left := fun i ↦ 𝒱.map_prop i
    refine HilbertFamily.eq_of_baseChange_eq_of_isOpenImmersion X p 𝒱.exists_eq fun i ↦ ?_
    let q : Over.mk (𝒱.f i ≫ T'.hom) ⟶ Over.mk (𝒰.f i ≫ T.hom) :=
      Over.homMk (pullback.snd a.left (𝒰.f i)) (by
        change pullback.snd _ _ ≫ 𝒰.f i ≫ T.hom = pullback.fst _ _ ≫ T'.hom
        rw [← pullback.condition_assoc, Over.w a])
    have h : p i ≫ a = q ≫ g i := Over.OverMorphism.ext pullback.condition
    calc baseChange X (p i) (baseChange X a Z) = baseChange X q (baseChange X (g i) Z) := by
          rw [← baseChange_comp, ← baseChange_comp, h]
      _ = baseChange X q (x (g i) (hg i)) := by rw [hZ i]
      _ = baseChange X (p i) (x a ha) := (hx (p i) q ha (hg i) h).symm
  · exact HilbertFamily.eq_of_baseChange_eq_of_isOpenImmersion X g 𝒰.exists_eq fun i ↦
      (hZ' (g i) (hg i)).trans (hZ i).symm

end DCAG.Hilbert

end
