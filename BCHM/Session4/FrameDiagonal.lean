module

public import BCHM.Session4.FibreOrder
public import BCHM.Session4.FrameRestriction

/-! A section whose generic value is one on the diagonal determines
the vertical multiplicity of the whole connected fibre. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Order
open scoped Classical
universe u
namespace BCHM.BPF.RationalFrames
variable {S T W Z : Scheme.{u}} [IsIntegral T] [IsIntegral W] {L : Line S}
    {g : T ⟶ S} {q : T ⟶ Z} {m : ℕ}

omit [IsIntegral T] in
private theorem restrictSpecialization (v : W ⟶ T) (x w : W) (h : w ⤳ x) (u : T.presheaf.stalk (v x)) :
    algebraMap (W.presheaf.stalk w) W.functionField
      (v.stalkMap w (T.presheaf.stalkSpecializes
        (v.base.hom.map_specializes h) u)) =
    algebraMap (W.presheaf.stalk x) W.functionField (v.stalkMap x u) := by
  rw [Scheme.Hom.stalkSpecializes_stalkMap_apply v _ _ h]
  exact specialize h (v.stalkMap x u)

private theorem diagonalZero (v : W ⟶ T) (x : W)
    (t u : T.presheaf.stalk (v x)) (ht : ¬ IsUnit t) (hu : IsUnit u)
    (ht' : algebraMap _ T.functionField t ≠ 0)
    (c : T.presheaf.stalk (v (genericPoint W))) (hc : v.stalkMap (genericPoint W) c = 1)
    (a : ℤ) (b : ℕ)
    (he : algebraMap _ T.functionField u * algebraMap _ T.functionField c ^ b =
      algebraMap _ T.functionField t ^ a) : a = 0 := by
  let w := genericPoint W
  let ψ := T.presheaf.stalkSpecializes (v.base.hom.map_specializes (genericPoint_specializes x))
  let φ := (algebraMap (W.presheaf.stalk x) W.functionField).comp (v.stalkMap x).hom
  have hinj : Function.Injective (algebraMap (W.presheaf.stalk x) W.functionField) :=
    IsFractionRing.injective _ _
  have hnon : ¬ IsUnit (v.stalkMap x t) := fun h => ht ((isUnit_map_iff (v.stalkMap x).hom _).mp h)
  let θ : T.presheaf.stalk (v w) →+* W.functionField :=
    (W.presheaf.stalkSpecializes (genericPoint_specializes w)).hom.comp (v.stalkMap w).hom
  have hθ (r : T.presheaf.stalk (v x)) : θ (ψ r) = φ r := restrictSpecialization v x w (genericPoint_specializes x) r
  have hc' : θ c = 1 := by
    change W.presheaf.stalkSpecializes _ (v.stalkMap (genericPoint W) c) = 1
    rw [hc,map_one]
  have ha (r : T.presheaf.stalk (v x)) : algebraMap _ T.functionField (ψ r) =
      algebraMap _ T.functionField r := specialize _ _
  rcases a with n|n
  · rw [Int.ofNat_eq_natCast,zpow_natCast] at he
    have h : ψ u * c^b = (ψ t)^n := by
      apply IsFractionRing.injective _ T.functionField
      rw [map_mul,map_pow,map_pow,ha,ha]
      exact he
    have h' := congrArg θ h
    rw [map_mul,map_pow,map_pow,hθ,hθ,hc',one_pow,mul_one] at h'
    have e : v.stalkMap x u = v.stalkMap x t ^ n := by
      apply hinj
      rw [map_pow]
      exact h'
    by_cases hn : n = 0
    · simp [hn]
    · exact (hnon ((isUnit_pow_iff hn).mp (e ▸ hu.map (v.stalkMap x).hom))).elim
  · rw [zpow_negSucc] at he
    have h : ψ u * c^b * (ψ t)^(n+1) = 1 := by
      apply IsFractionRing.injective _ T.functionField
      rw [map_mul,map_mul,map_pow,map_pow,ha,ha,map_one,he,inv_mul_cancel₀ (pow_ne_zero _ ht')]
    have h' := congrArg θ h
    rw [map_mul,map_mul,map_pow,map_pow,hθ,hθ,hc',one_pow,mul_one,map_one] at h'
    have e : v.stalkMap x u * v.stalkMap x t ^ (n+1) = 1 := by
      apply hinj
      rw [map_mul,map_pow,map_one]
      exact h'
    exact (hnon ((isUnit_pow_iff (Nat.succ_ne_zero n)).mp
      (isUnit_of_mul_isUnit_right (e.symm ▸ isUnit_one)))).elim

def divideBy (r : RationalFrames L g m) (c : T.functionField) (hc : c ≠ 0) :
    RationalFrames L g m where
  weight i := r.weight i / c
  ne i := div_ne_zero (r.ne i) hc
  trans i j x hi hj := by
    rw [r.trans i j x hi hj,mul_div_assoc]

theorem regularDivideBy {r : RationalFrames L g m} {x : T} (hx : r.RegularAt x)
    {c : T.functionField} (hc : c ≠ 0)
    (h : ∃ u : T.presheaf.stalk x, IsUnit u ∧ algebraMap _ T.functionField u = c) :
    (r.divideBy c hc).RegularAt x := by
  obtain ⟨u,hu,hc'⟩ := h
  intro i hi
  obtain ⟨w,hw,hw'⟩ := hx i hi
  obtain ⟨v,hv⟩ := isUnit_iff_exists_inv.mp hu
  have hunit : IsUnit v := isUnit_of_mul_isUnit_right (hv.symm ▸ isUnit_one)
  refine ⟨w * v,hw.mul hunit,?_⟩
  change _ = r.weight i / c
  rw [eq_div_iff hc,map_mul,hw',← hc',mul_assoc,← map_mul,mul_comm v u,hv,map_one,mul_one]

/-- A diagonal lift where the two bundles agree, witnessed by an
actual equality of the coefficients at the generic point of the lift. -/
def Agrees {f : T ⟶ S} (r : RationalFrames L g m) (s : RationalFrames L f m)
    (v : W ⟶ T) : Prop :=
  (∀ x : W, g (v x) = f (v x)) ∧
    ∀ i, g (v (genericPoint W)) ∈ L.V i →
      ∃ c : T.presheaf.stalk (v (genericPoint W)), v.stalkMap (genericPoint W) c = 1 ∧
        algebraMap _ T.functionField c = r.weight i / s.weight i

omit [IsIntegral W] in
private theorem sameGerm (a b : W ⟶ T) (h : a = b) (x : W)
    (u : T.presheaf.stalk (a x)) (w : T.presheaf.stalk (b x))
    (he : algebraMap _ T.functionField u = algebraMap _ T.functionField w) :
    a.stalkMap x u = b.stalkMap x w := by
  subst b
  rw [IsFractionRing.injective _ T.functionField he]

set_option backward.isDefEq.respectTransparency false in
theorem agreesOfRestriction {U : Scheme.{u}} [IsIntegral U] {r : RationalFrames L g m}
    {a b : U ⟶ T} {s : RationalFrames L (a ≫ g) m} {t : RationalFrames L (b ≫ g) m}
    (hs : r.Restricts a s) (ht : r.Restricts b t) (v : W ⟶ U) (he : v ≫ a = v ≫ b)
    (ha : r.RegularAt (a (v (genericPoint W)))) : s.Agrees t v := by
  have eq (x : W) : a (v x) = b (v x) := congrArg (fun j : W ⟶ T => j x) he
  refine ⟨fun x => congrArg g (eq x),?_⟩
  let z := genericPoint W
  intro i hi
  have hi' : g (b (v z)) ∈ L.V i := by rw [← eq]; exact hi
  obtain ⟨u,_,hu⟩ := ha i hi
  have hb : r.RegularAt (b (v z)) := by rw [← eq]; exact ha
  obtain ⟨w,hw,hw'⟩ := hb i hi'
  let x := a.stalkMap (v z) u
  let y := b.stalkMap (v z) w
  have xy : v.stalkMap z x = v.stalkMap z y := by
    have h := sameGerm (v ≫ a) (v ≫ b) he z u w (hu.trans hw'.symm)
    rw [Scheme.Hom.stalkMap_comp,Scheme.Hom.stalkMap_comp] at h
    exact h
  obtain ⟨l,hl⟩ := isUnit_iff_exists_inv.mp (hw.map (b.stalkMap (v z)).hom)
  change y * l = 1 at hl
  refine ⟨x*l,?_,?_⟩
  · rw [map_mul,xy,← map_mul,hl,map_one]
  · have Hx : algebraMap _ U.functionField x = s.weight i := hs _ i hi u hu
    have Hy : algebraMap _ U.functionField y = t.weight i := ht _ i hi' w hw'
    rw [eq_div_iff (t.ne i),map_mul,Hx,← Hy,mul_assoc,← map_mul,mul_comm l y,hl,map_one,mul_one]

/-- For a map with connected fibres, any two generically regular
systems agreeing on a diagonal have equal orders, provided no divisor
maps into codimension two. The second system is pulled up from the
base in the sense that its charts are constant on fibres. -/
theorem verticalOrders [IsLocallyNoetherian T] [CompactSpace T] (hT : IsNormal T)
    [IsIntegral Z] (q : T ⟶ Z) [IsProper q] (hsur : Function.Surjective q)
    (hc : ∀ z : Z, PreconnectedSpace (q.fiber z))
    (hp : ∀ x : T, coheight x = 1 → q x = genericPoint Z ∨ coheight (q x) = 1)
    {f : T ⟶ S} {r : RationalFrames L g m} {s : RationalFrames L f m}
    (hgen : ∀ z : Z, ∃ n : ℕ, 0 < n ∧ Generates L (q.fiberι z ≫ g) n ⊤)
    (hf : ∀ x y : T, q x = q y → f x = f y)
    (hη : ∀ x : T, q x = genericPoint Z → r.RegularAt x ∧ s.RegularAt x)
    (v : W ⟶ T) (hv : Function.Surjective (v ≫ q)) (he : r.Agrees s v) :
    r.SameOrders s := by
  refine sameOrders_of_eq hT fun y hy i j hi hj => ?_
  rcases hp y hy with hg|hz
  · rw [order_zero (hη y hg).1 i hi,order_zero (hη y hg).2 j hj]
  let z := q y
  obtain ⟨x,hx⟩ := hv z
  have hj' : g (v x) ∈ L.V j := by rw [he.1 x,hf (v x) y hx]; exact hj
  have hjη : g (v (genericPoint W)) ∈ L.V j :=
    ((genericPoint_specializes x).map (v ≫ g).continuous).mem_open (L.V j).isOpen hj'
  obtain ⟨c,hc',hc''⟩ := he.2 j hjη
  let r' := r.divideBy _ (s.ne j)
  have reg (w : T) (hw : q w = genericPoint Z) : r'.RegularAt w := by
    have hjw : f w ∈ L.V j := by
      obtain ⟨u,hu⟩ := hsur (genericPoint Z)
      have h : f u ∈ L.V j := by
        have hgen : q (genericPoint T) = genericPoint Z := by
          have ht := (genericPoint_specializes u).map q.continuous
          rw [hu] at ht
          exact (ht.antisymm (genericPoint_specializes _)).eq
        rw [hf _ (genericPoint T) (hu.trans hgen.symm)]
        exact ((genericPoint_specializes y).map f.continuous).mem_open (L.V j).isOpen hj
      rw [hf _ u (hw.trans hu.symm)]
      exact h
    exact regularDivideBy (hη w hw).1 (s.ne j) ((hη w hw).2 j hjw)
  have := hc z
  obtain ⟨n,hn,hg⟩ := hgen z
  obtain ⟨A,a,b,hA,hb,hzero,_,hu⟩ := fibreProportional hT q hsur hz ⟨y,rfl,hy⟩ r' reg hn hg
  obtain ⟨t,ht,ht'⟩ := hzero (v x) hx
  obtain ⟨u,hunit,he'⟩ := hu (v x) hx j hj'
  have heq : a = 0 := by
    have ec : algebraMap _ T.functionField c = r'.weight j := hc''
    refine diagonalZero v x t u ht hunit (ht' ▸ hA) c hc' a b ?_
    rw [he',ec,ht',div_mul_cancel₀ _ (pow_ne_zero _ (r'.ne j))]
  obtain ⟨w,hw,hw'⟩ := hu y rfl i hi
  rw [heq,zpow_zero,one_div] at hw'
  have hh : T.ord ((r'.weight i ^ b)⁻¹) y = 0 := by
    rw [← hw',Scheme.ord_algebraMap_eq_zero_of_isUnit hw]
  change T.ord (((r.weight i / s.weight j) ^ b)⁻¹) y = 0 at hh
  rw [Scheme.ord_inv,neg_eq_zero,Scheme.ord_pow,Scheme.ord_div _ (r.ne i) (s.ne j)] at hh
  exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (by exact_mod_cast hb.ne'))

end BCHM.BPF.RationalFrames
end
