theory Dependency_Pairs
  imports Termination Unification "HOL-Library.Multiset" "HOL-Library.Infinite_Set"
begin

section \<open>The dependency pair method\<close>

text \<open>Ohlebusch, Section 5.4, up to Corollary 5.4.19.\<close>

subsection \<open>Reduction pairs and stable-strict relations\<close>

text \<open>Definition 5.4.1. A quasi-rewrite ordering is a quasi-ordering that is a rewrite
  relation, i.e.\ closed under contexts and substitutions.\<close>

definition quasi_rewrite_ordering :: "('f, 'v) term rel \<Rightarrow> bool" where
  "quasi_rewrite_ordering q \<longleftrightarrow> quasi_ordering q \<and> rewrite_relation q"

definition reduction_pair :: "('f, 'v) term rel \<Rightarrow> ('f, 'v) term rel \<Rightarrow> bool" where
  "reduction_pair q p \<longleftrightarrow> quasi_rewrite_ordering q \<and> partial_ordering p \<and> closed_subst p \<and>
     well_founded p \<and> (q O p \<subseteq> p \<or> p O q \<subseteq> p)"

text \<open>The strict part \<open>\<succ>\<^sub>s\<close> of a quasi-ordering \<open>\<succeq>\<close>: \<open>t \<succ>\<^sub>s u\<close> iff \<open>t \<succeq> u\<close> and \<open>\<not> u \<succeq> t\<close>.\<close>

definition strict_part :: "'a rel \<Rightarrow> 'a rel" where
  "strict_part q = q - q\<inverse>"

text \<open>A substitution is ground if it maps every variable to a ground term. Since our terms
  are not restricted to a signature, ground terms always exist (e.g.\ any constant), which
  matches the book's assumption that every signature contains a constant.\<close>

definition ground_subst :: "('f, 'v) subst \<Rightarrow> bool" where
  "ground_subst \<sigma> \<longleftrightarrow> (\<forall>x. ground (\<sigma> x))"

lemma ground_subst_const: "ground_subst (\<lambda>x. Fun c [])"
  unfolding ground_subst_def by simp

lemma ground_subst_apply: "ground_subst \<sigma> \<Longrightarrow> ground (\<sigma> \<cdot> t)"
  unfolding ground_subst_def ground_def by (simp add: vars_subst_apply)

lemma ground_subst_compose: "ground_subst \<sigma> \<Longrightarrow> ground_subst (\<sigma> \<circ>\<^sub>s \<tau>)"
  unfolding ground_subst_def subst_compose_def by (simp add: ground_subst_apply[unfolded ground_subst_def])

text \<open>Definition 5.4.3: the stable-strict relation \<open>\<succ>\<^sub>s\<^sub>s\<close> corresponding to \<open>\<succeq>\<close>.\<close>

definition stable_strict :: "('f, 'v) term rel \<Rightarrow> ('f, 'v) term rel" where
  "stable_strict q = {(s, t). \<forall>\<sigma>. ground_subst \<sigma> \<longrightarrow> (\<sigma> \<cdot> s, \<sigma> \<cdot> t) \<in> strict_part q}"

lemma stable_strictI:
  "(\<And>\<sigma>. ground_subst \<sigma> \<Longrightarrow> (\<sigma> \<cdot> s, \<sigma> \<cdot> t) \<in> q \<and> (\<sigma> \<cdot> t, \<sigma> \<cdot> s) \<notin> q) \<Longrightarrow> (s, t) \<in> stable_strict q"
  unfolding stable_strict_def strict_part_def by blast

lemma stable_strictD:
  "(s, t) \<in> stable_strict q \<Longrightarrow> ground_subst \<sigma> \<Longrightarrow> (\<sigma> \<cdot> s, \<sigma> \<cdot> t) \<in> q \<and> (\<sigma> \<cdot> t, \<sigma> \<cdot> s) \<notin> q"
  unfolding stable_strict_def strict_part_def by blast

text \<open>Lemma 5.4.4. Statements (1) and (3) hold for every relation.\<close>

lemma stable_strict_irrefl: "(t, t) \<notin> stable_strict q" \<comment> \<open>(1)\<close>
  using stable_strictD[OF _ ground_subst_const[of undefined], of t t q] by blast

lemma stable_strict_closed_subst: \<comment> \<open>(3)\<close>
  fixes q :: "('f, 'v) term rel"
  shows "closed_subst (stable_strict q)"
  unfolding closed_subst_def
proof (intro allI impI)
  fix s t \<sigma> assume st: "(s, t) \<in> stable_strict q"
  show "(\<sigma> \<cdot> s, \<sigma> \<cdot> t) \<in> stable_strict q"
  proof (rule stable_strictI)
    fix \<tau> :: "('f, 'v) subst" assume "ground_subst \<tau>"
    then have "ground_subst (\<tau> \<circ>\<^sub>s \<sigma>)" by (rule ground_subst_compose)
    from stable_strictD[OF st this] show "(\<tau> \<cdot> \<sigma> \<cdot> s, \<tau> \<cdot> \<sigma> \<cdot> t) \<in> q \<and> (\<tau> \<cdot> \<sigma> \<cdot> t, \<tau> \<cdot> \<sigma> \<cdot> s) \<notin> q"
      by simp
  qed
qed

lemma stable_strict_trans: \<comment> \<open>(2)\<close>
  fixes q :: "('f, 'v) term rel"
  assumes "trans q" shows "trans (stable_strict q)"
proof (rule transI)
  fix s t u assume st: "(s, t) \<in> stable_strict q" and tu: "(t, u) \<in> stable_strict q"
  show "(s, u) \<in> stable_strict q"
  proof (rule stable_strictI)
    fix \<sigma> :: "('f, 'v) subst" assume \<sigma>: "ground_subst \<sigma>"
    from stable_strictD[OF st \<sigma>] stable_strictD[OF tu \<sigma>] assms
    show "(\<sigma> \<cdot> s, \<sigma> \<cdot> u) \<in> q \<and> (\<sigma> \<cdot> u, \<sigma> \<cdot> s) \<notin> q" by (meson transD)
  qed
qed

lemma strict_part_subset_stable_strict: \<comment> \<open>(4)\<close>
  assumes "closed_subst (strict_part q)"
  shows "strict_part q \<subseteq> stable_strict q"
  using assms unfolding closed_subst_def strict_part_def stable_strict_def by blast

lemma well_founded_stable_strict: \<comment> \<open>(5)\<close>
  assumes "well_founded (strict_part q)"
  shows "well_founded (stable_strict q)"
proof -
  let ?\<sigma> = "\<lambda>x. Fun undefined []"
  have "(stable_strict q)\<inverse> \<subseteq> inv_image ((strict_part q)\<inverse>) (\<lambda>t. ?\<sigma> \<cdot> t)"
    using stable_strictD[OF _ ground_subst_const[of undefined], of _ _ q]
    by (auto simp: strict_part_def)
  then show ?thesis
    using assms unfolding well_founded_iff_wf by (blast intro: wf_subset)
qed

lemma quasi_stable_strict_trans: \<comment> \<open>(6)\<close>
  fixes q :: "('f, 'v) term rel"
  assumes "trans q" and "closed_subst q" and "(s, t) \<in> q" and "(t, u) \<in> stable_strict q"
  shows "(s, u) \<in> stable_strict q"
proof (rule stable_strictI)
  fix \<sigma> :: "('f, 'v) subst" assume \<sigma>: "ground_subst \<sigma>"
  have "(\<sigma> \<cdot> s, \<sigma> \<cdot> t) \<in> q" using assms(2,3) by (rule closed_substD)
  with stable_strictD[OF assms(4) \<sigma>] assms(1)
  show "(\<sigma> \<cdot> s, \<sigma> \<cdot> u) \<in> q \<and> (\<sigma> \<cdot> u, \<sigma> \<cdot> s) \<notin> q" by (meson transD)
qed

lemma stable_strict_quasi_trans: \<comment> \<open>(7)\<close>
  fixes q :: "('f, 'v) term rel"
  assumes "trans q" and "closed_subst q" and "(s, t) \<in> stable_strict q" and "(t, u) \<in> q"
  shows "(s, u) \<in> stable_strict q"
proof (rule stable_strictI)
  fix \<sigma> :: "('f, 'v) subst" assume \<sigma>: "ground_subst \<sigma>"
  have "(\<sigma> \<cdot> t, \<sigma> \<cdot> u) \<in> q" using assms(2,4) by (rule closed_substD)
  with stable_strictD[OF assms(3) \<sigma>] assms(1)
  show "(\<sigma> \<cdot> s, \<sigma> \<cdot> u) \<in> q \<and> (\<sigma> \<cdot> u, \<sigma> \<cdot> s) \<notin> q" by (meson transD)
qed

lemma stable_strict_subset_strict_part: \<comment> \<open>(8)\<close>
  assumes "total q" and "closed_subst q"
  shows "stable_strict q \<subseteq> strict_part q"
proof
  fix p assume p: "p \<in> stable_strict q"
  obtain s t where [simp]: "p = (s, t)" by (cases p)
  let ?\<sigma> = "\<lambda>x. Fun undefined []"
  have st: "(?\<sigma> \<cdot> s, ?\<sigma> \<cdot> t) \<in> q" and ts: "(?\<sigma> \<cdot> t, ?\<sigma> \<cdot> s) \<notin> q"
    using stable_strictD[OF p[simplified] ground_subst_const[of undefined]] by blast+
  then have "s \<noteq> t" by blast
  have "(t, s) \<notin> q" using ts closed_substD[OF assms(2)] by blast
  with \<open>s \<noteq> t\<close> assms(1) have "(s, t) \<in> q" unfolding total_on_def by blast
  with \<open>(t, s) \<notin> q\<close> show "p \<in> strict_part q" by (simp add: strict_part_def)
qed

text \<open>Definition 5.4.5. From now on \<open>\<succ>\<close> always denotes the stable-strict relation of \<open>\<succeq>\<close>.
  A quasi-ordering is well-founded if its stable-strict relation is, and a quasi-reduction
  ordering is a well-founded quasi-rewrite ordering.\<close>

definition quasi_reduction_ordering :: "('f, 'v) term rel \<Rightarrow> bool" where
  "quasi_reduction_ordering q \<longleftrightarrow> quasi_rewrite_ordering q \<and> well_founded (stable_strict q)"

lemma quasi_reduction_orderingD:
  assumes "quasi_reduction_ordering q"
  shows "refl q" "trans q" "closed_subst q" "compatible_ops q" "well_founded (stable_strict q)"
  using assms
  unfolding quasi_reduction_ordering_def quasi_rewrite_ordering_def quasi_ordering_def
    rewrite_relation_def by auto

text \<open>By Lemma 5.4.4, a quasi-reduction ordering and its stable-strict relation form a
  reduction pair.\<close>

lemma quasi_reduction_ordering_reduction_pair:
  assumes "quasi_reduction_ordering q"
  shows "reduction_pair q (stable_strict q)"
proof -
  note q = quasi_reduction_orderingD[OF assms]
  have "partial_ordering (stable_strict q)"
    unfolding partial_ordering_def irrefl_def
    using stable_strict_irrefl stable_strict_trans[OF q(2)] by blast
  moreover have "q O stable_strict q \<subseteq> stable_strict q"
    using quasi_stable_strict_trans[OF q(2,3)] by blast
  ultimately show ?thesis
    using assms q(5) stable_strict_closed_subst
    unfolding reduction_pair_def quasi_reduction_ordering_def by blast
qed

subsection \<open>Renaming function symbols\<close>

text \<open>Renaming the function symbols of a term by \<open>h\<close> commutes with substitutions,
  subterms and replacement, hence it maps rewrite steps to rewrite steps.\<close>

fun fmap :: "('f \<Rightarrow> 'g) \<Rightarrow> ('f, 'v) term \<Rightarrow> ('g, 'v) term" where
  "fmap h (Var x) = Var x"
| "fmap h (Fun f ts) = Fun (h f) (map (fmap h) ts)"

lemma fmap_subst_apply: "fmap h (\<sigma> \<cdot> t) = (fmap h \<circ> \<sigma>) \<cdot> fmap h t"
  by (induct t) auto

lemma fmap_comp [simp]: "fmap g (fmap h t) = fmap (g \<circ> h) t"
  by (induct t) auto

lemma fmap_id [simp]: "fmap (\<lambda>f. f) t = t"
  by (induct t) (auto simp: map_idI)

lemma vars_fmap [simp]: "vars (fmap h t) = vars t"
  by (induct t) auto

lemma mem_poss_fmap [simp]: "p \<in> poss (fmap h t) \<longleftrightarrow> p \<in> poss t"
proof (induct t arbitrary: p)
  case (Fun f ts)
  then show ?case by (cases p) auto
qed simp

lemma fmap_subt_at: "p \<in> poss t \<Longrightarrow> fmap h (t |_ p) = fmap h t |_ p"
proof (induct t arbitrary: p)
  case (Fun f ts)
  then show ?case by (cases p) auto
qed simp

lemma fmap_replace_at: "p \<in> poss t \<Longrightarrow> fmap h (t\<lbrakk>p \<leftarrow> u\<rbrakk>) = (fmap h t)\<lbrakk>p \<leftarrow> fmap h u\<rbrakk>"
proof (induct t arbitrary: p)
  case (Fun f ts)
  then show ?case by (cases p) (auto simp: map_update)
qed simp

definition fmap_trs :: "('f \<Rightarrow> 'g) \<Rightarrow> ('f, 'v) term rel \<Rightarrow> ('g, 'v) term rel" where
  "fmap_trs h R = (\<lambda>(l, r). (fmap h l, fmap h r)) ` R"

lemma rstep_fmap:
  assumes "(s, t) \<in> rstep R"
  shows "(fmap h s, fmap h t) \<in> rstep (fmap_trs h R)"
proof -
  from assms obtain l r p \<sigma> where "(l, r) \<in> R" "p \<in> poss s" "s |_ p = \<sigma> \<cdot> l"
    and "t = s\<lbrakk>p \<leftarrow> \<sigma> \<cdot> r\<rbrakk>" by (rule rstepE)
  then show ?thesis
    by (intro rstepI[where l = "fmap h l" and r = "fmap h r" and p = p and \<sigma> = "fmap h \<circ> \<sigma>"])
      (auto simp: fmap_trs_def fmap_subt_at[symmetric] fmap_replace_at fmap_subst_apply)
qed

lemma rtrancl_rstep_fmap:
  "(s, t) \<in> (rstep R)\<^sup>* \<Longrightarrow> (fmap h s, fmap h t) \<in> (rstep (fmap_trs h R))\<^sup>*"
  by (induct rule: rtrancl_induct) (auto intro: rtrancl_into_rtrancl rstep_fmap)

lemma fmap_trs_comp [simp]: "fmap_trs g (fmap_trs h R) = fmap_trs (g \<circ> h) R"
  by (force simp: fmap_trs_def)

lemma fmap_trs_id [simp]: "fmap_trs (\<lambda>f. f) R = R"
  by (force simp: fmap_trs_def)

subsection \<open>Rewriting below a function symbol\<close>

lemma closed_ops_args:
  assumes "refl r" and "trans r" and "compatible_ops r" and "length ss = length ts"
    and "\<And>i. i < length ts \<Longrightarrow> (ss ! i, ts ! i) \<in> r"
  shows "(Fun f ss, Fun f ts) \<in> r"
  using assms refl_trans_compatible_ops_iff_closed_ops[of r]
  unfolding closed_ops_def by (auto simp: list_all2_conv_all_nth)

lemma rtrancl_rstep_args:
  assumes "length ss = length ts" and "\<And>i. i < length ts \<Longrightarrow> (ss ! i, ts ! i) \<in> (rstep E)\<^sup>*"
  shows "(Fun f ss, Fun f ts) \<in> (rstep E)\<^sup>*"
  using assms compatible_ops_rtrancl[OF compatible_ops_rstep]
  by (intro closed_ops_args) (auto simp: refl_rtrancl trans_rtrancl)

text \<open>A step from \<open>f(s\<^sub>1, \<dots>, s\<^sub>n)\<close> is either a root step or a step in one argument.\<close>

lemma rstep_Fun_cases:
  assumes "(Fun f ss, u) \<in> rstep E"
  shows "(\<exists>(l, r) \<in> E. \<exists>\<sigma>. \<sigma> \<cdot> l = Fun f ss \<and> u = \<sigma> \<cdot> r) \<or>
    (\<exists>i t. i < length ss \<and> (ss ! i, t) \<in> rstep E \<and> u = Fun f (ss[i := t]))"
proof -
  from assms obtain l r p \<sigma> where lr: "(l, r) \<in> E" and p: "p \<in> poss (Fun f ss)"
    and l: "Fun f ss |_ p = \<sigma> \<cdot> l" and u: "u = (Fun f ss)\<lbrakk>p \<leftarrow> \<sigma> \<cdot> r\<rbrakk>" by (rule rstepE)
  show ?thesis
  proof (cases p)
    case Nil
    with lr l u show ?thesis by auto
  next
    case (Cons i q)
    with p l have "i < length ss" "q \<in> poss (ss ! i)" "ss ! i |_ q = \<sigma> \<cdot> l" by auto
    with lr have "(ss ! i, (ss ! i)\<lbrakk>q \<leftarrow> \<sigma> \<cdot> r\<rbrakk>) \<in> rstep E" by (auto intro: rstepI)
    with Cons u \<open>i < length ss\<close> show ?thesis by auto
  qed
qed

text \<open>If no rule applies at the root of \<open>f(s\<^sub>1, \<dots>, s\<^sub>n)\<close>, every reduct has the form
  \<open>f(t\<^sub>1, \<dots>, t\<^sub>n)\<close> with \<open>s\<^sub>i \<rightarrow>\<^sup>* t\<^sub>i\<close>.\<close>

definition root_stable :: "('f, 'v) term rel \<Rightarrow> 'f \<Rightarrow> nat \<Rightarrow> bool" where
  "root_stable E f n \<longleftrightarrow> (\<forall>(l, r) \<in> E. (\<forall>x. l \<noteq> Var x) \<and> (\<forall>ls. l = Fun f ls \<longrightarrow> length ls \<noteq> n))"

lemma rstep_root_stable:
  assumes "(Fun f ss, u) \<in> rstep E" and "root_stable E f (length ss)"
  obtains i t where "i < length ss" and "(ss ! i, t) \<in> rstep E" and "u = Fun f (ss[i := t])"
proof -
  have "\<not> (\<exists>(l, r) \<in> E. \<exists>\<sigma>. \<sigma> \<cdot> l = Fun f ss \<and> u = \<sigma> \<cdot> r)"
  proof
    assume "\<exists>(l, r) \<in> E. \<exists>\<sigma>. \<sigma> \<cdot> l = Fun f ss \<and> u = \<sigma> \<cdot> r"
    then obtain l r \<sigma> where "(l, r) \<in> E" and l: "\<sigma> \<cdot> l = Fun f ss" by blast
    with assms(2) show False unfolding root_stable_def by (cases l) auto
  qed
  with rstep_Fun_cases[OF assms(1)] that show ?thesis by blast
qed

lemma rtrancl_rstep_root_stable:
  assumes "(Fun f ss, u) \<in> (rstep E)\<^sup>*" and "root_stable E f (length ss)"
  obtains ts where "u = Fun f ts" and "length ts = length ss"
    and "\<And>i. i < length ss \<Longrightarrow> (ss ! i, ts ! i) \<in> (rstep E)\<^sup>*"
proof -
  from assms(1) have "\<exists>ts. u = Fun f ts \<and> length ts = length ss \<and>
    (\<forall>i < length ss. (ss ! i, ts ! i) \<in> (rstep E)\<^sup>*)"
  proof (induct rule: rtrancl_induct)
    case base
    then show ?case by auto
  next
    case (step u v)
    then obtain ts where u: "u = Fun f ts" and len: "length ts = length ss"
      and ts: "\<forall>i < length ss. (ss ! i, ts ! i) \<in> (rstep E)\<^sup>*" by blast
    from step(2) u assms(2) len obtain i t where "i < length ts" "(ts ! i, t) \<in> rstep E"
      and "v = Fun f (ts[i := t])" by (auto elim: rstep_root_stable)
    with ts len show ?case
      by (intro exI[of _ "ts[i := t]"]) (auto simp: nth_list_update intro: rtrancl_into_rtrancl)
  qed
  with that show ?thesis by blast
qed

subsection \<open>Tuple symbols and dependency pairs\<close>

text \<open>For every symbol \<open>f\<close> a new tuple symbol \<open>F\<close> is introduced. We write \<open>Sym f\<close> for the
  original symbol \<open>f\<close> and \<open>Tup f\<close> for the tuple symbol \<open>F\<close>. A term or a TRS over the
  original symbols is embedded into the extended signature by \<open>lift\<close>; \<open>unmark\<close> maps both
  \<open>f\<close> and \<open>F\<close> back to \<open>f\<close>.\<close>

datatype 'f dpsym = Sym 'f | Tup 'f

fun unmark :: "'f dpsym \<Rightarrow> 'f" where
  "unmark (Sym f) = f"
| "unmark (Tup f) = f"

abbreviation lift :: "('f, 'v) term \<Rightarrow> ('f dpsym, 'v) term" where
  "lift \<equiv> fmap Sym"

abbreviation lift_trs :: "('f, 'v) term rel \<Rightarrow> ('f dpsym, 'v) term rel" where
  "lift_trs \<equiv> fmap_trs Sym"

lemma unmark_comp_Sym [simp]: "unmark \<circ> Sym = (\<lambda>f. f)"
  by auto

lemma lift_subst_apply: "lift (\<sigma> \<cdot> t) = (lift \<circ> \<sigma>) \<cdot> lift t"
  by (rule fmap_subst_apply)

text \<open>A map that sends steps to steps reflects termination.\<close>

lemma terminating_from_map:
  assumes "terminating_from r' (h a)" and "\<And>s t. (s, t) \<in> r \<Longrightarrow> (h s, h t) \<in> r'"
  shows "terminating_from r a"
  unfolding terminating_from_def
proof
  assume "\<exists>f. f 0 = a \<and> (\<forall>n. (f n, f (Suc n)) \<in> r)"
  then obtain f where "f 0 = a" and "\<forall>n. (f n, f (Suc n)) \<in> r" by blast
  with assms(2) have "(h \<circ> f) 0 = h a \<and> (\<forall>n. ((h \<circ> f) n, (h \<circ> f) (Suc n)) \<in> r')" by simp
  with assms(1) show False unfolding terminating_from_def by blast
qed

lemma terminating_from_unmark:
  assumes "terminating_from (rstep R) (fmap unmark u)"
  shows "terminating_from (rstep (lift_trs R)) u"
  using assms
proof (rule terminating_from_map)
  fix s t assume "(s, t) \<in> rstep (lift_trs R)"
  from rstep_fmap[OF this, of unmark] show "(fmap unmark s, fmap unmark t) \<in> rstep R" by simp
qed

lemma terminating_from_lift:
  assumes "terminating_from (rstep (lift_trs R)) (lift t)"
  shows "terminating_from (rstep R) t"
  using assms by (rule terminating_from_map) (rule rstep_fmap)
lemma terminating_trs_lift_iff: "terminating_trs (lift_trs R) \<longleftrightarrow> terminating_trs R"
  using terminating_from_unmark terminating_from_lift
  unfolding is_terminating_iff_terminating_from by blast

text \<open>The defined symbols of \<open>R\<close> are the root symbols of its left-hand sides. Since terms are
  not restricted to a signature, a symbol is identified with its arity.\<close>

definition defined :: "('f, 'v) term rel \<Rightarrow> 'f \<times> nat \<Rightarrow> bool" where
  "defined R fn \<longleftrightarrow> (\<exists>ls r. (Fun (fst fn) ls, r) \<in> R \<and> length ls = snd fn)"

lemma defined_iff: "defined R (f, n) \<longleftrightarrow> (\<exists>ls r. (Fun f ls, r) \<in> R \<and> length ls = n)"
  by (simp add: defined_def)

text \<open>Definition 5.4.6. If \<open>f(s\<^sub>1, \<dots>, s\<^sub>n) \<rightarrow> C[g(t\<^sub>1, \<dots>, t\<^sub>m)]\<close> is a rule of \<open>R\<close> and \<open>g\<close> is
  defined, then \<open>(F(s\<^sub>1, \<dots>, s\<^sub>n), G(t\<^sub>1, \<dots>, t\<^sub>m))\<close> is a dependency pair of \<open>R\<close>.\<close>

definition DP :: "('f, 'v) term rel \<Rightarrow> ('f dpsym, 'v) term rel" where
  "DP R = {(Fun (Tup f) (map lift ss), Fun (Tup g) (map lift ts)) | f ss r g ts.
     (Fun f ss, r) \<in> R \<and> r \<unrhd> Fun g ts \<and> defined R (g, length ts)}"

lemma DPI:
  assumes "(Fun f ss, r) \<in> R" and "r \<unrhd> Fun g ts" and "defined R (g, length ts)"
  shows "(Fun (Tup f) (map lift ss), Fun (Tup g) (map lift ts)) \<in> DP R"
  using assms unfolding DP_def by blast

lemma DPE:
  assumes "(s, t) \<in> DP R"
  obtains f ss r g ts where "s = Fun (Tup f) (map lift ss)" and "t = Fun (Tup g) (map lift ts)"
    and "(Fun f ss, r) \<in> R" and "r \<unrhd> Fun g ts" and "defined R (g, length ts)"
  using assms unfolding DP_def by blast

text \<open>Tuple symbols do not occur in the lifted system, so no rule of \<open>R\<close> applies at a tuple
  symbol: \<open>F(s\<^sub>1, \<dots>, s\<^sub>n)\<close> can only be rewritten in its arguments.\<close>

lemma root_stable_Tup:
  assumes "\<And>l r x. (l, r) \<in> R \<Longrightarrow> l \<noteq> Var x"
  shows "root_stable (lift_trs R) (Tup f) n"
  unfolding root_stable_def fmap_trs_def
proof (clarify)
  fix l r assume "(l, r) \<in> R"
  with assms obtain g ls where "l = Fun g ls" by (cases l) auto
  then show "(\<forall>x. fmap Sym l \<noteq> Var x) \<and> (\<forall>ls'. fmap Sym l = Fun (Tup f) ls' \<longrightarrow> length ls' \<noteq> n)"
    by simp
qed

subsection \<open>Auxiliary results on termination\<close>

text \<open>If no rule applies at the root of \<open>f(s\<^sub>1, \<dots>, s\<^sub>n)\<close> and all \<open>s\<^sub>i\<close> terminate, then
  \<open>f(s\<^sub>1, \<dots>, s\<^sub>n)\<close> terminates.\<close>

lemma terminating_from_root_stable:
  assumes "\<forall>s \<in> set ss. terminating_from (rstep E) s" and "root_stable E f (length ss)"
  shows "terminating_from (rstep E) (Fun f ss)"
proof -
  have "terminating_from (arg_step (rstep E)) ss"
    using assms(1) by (rule terminating_from_arg_step)
  then show ?thesis using assms(2)
  proof (induct ss rule: terminating_from_induct)
    case (less ss)
    show ?case unfolding terminating_from_iff_acc
    proof (rule accI)
      fix u assume "(u, Fun f ss) \<in> (rstep E)\<inverse>"
      then obtain i t where i: "i < length ss" and step: "(ss ! i, t) \<in> rstep E"
        and u: "u = Fun f (ss[i := t])"
        using less.prems by (auto elim: rstep_root_stable)
      have "terminating_from (rstep E) (Fun f (ss[i := t]))"
        using less.hyps(2)[OF arg_step_list_update[OF i step]] less.prems by simp
      then show "u \<in> Wellfounded.acc ((rstep E)\<inverse>)" by (simp add: u terminating_from_iff_acc)
    qed
  qed
qed

lemma terminating_from_supteq:
  assumes "terminating_from (rstep E) s" and "s \<unrhd> t"
  shows "terminating_from (rstep E) t"
proof -
  from assms(2) obtain p where p: "p \<in> poss s" and t: "s |_ p = t" by (auto simp: supteq_def)
  have "terminating_from (rstep E) (s\<lbrakk>p \<leftarrow> t\<rbrakk>)"
    using assms(1) p t by (metis replace_at_subt_at)
  then show ?thesis
  proof (rule terminating_from_map[where h = "\<lambda>u. s\<lbrakk>p \<leftarrow> u\<rbrakk>"])
    fix u v assume "(u, v) \<in> rstep E"
    then show "(s\<lbrakk>p \<leftarrow> u\<rbrakk>, s\<lbrakk>p \<leftarrow> v\<rbrakk>) \<in> rstep E"
      using compatible_ctxtD[OF compatible_ops_iff_ctxt[THEN iffD1, OF compatible_ops_rstep] _ p]
      by blast
  qed
qed

text \<open>If \<open>a\<^sub>0 \<rightarrow>\<^sup>+ w\<^sub>0 \<unrhd> a\<^sub>1 \<rightarrow>\<^sup>+ w\<^sub>1 \<unrhd> a\<^sub>2 \<rightarrow>\<^sup>+ \<cdots>\<close>, then \<open>a\<^sub>0\<close> does not terminate: each \<open>a\<^sub>i\<close> can be
  replaced in its context by \<open>w\<^sub>i\<close>, which contains \<open>a\<^sub>i\<^sub>+\<^sub>1\<close>. Formally, we show by induction
  along the reductions of a terminating term \<open>x\<close> that no reduct of \<open>x\<close> contains some \<open>a\<^sub>k\<close>.\<close>

lemma nonterminating_trancl_supteq:
  assumes r: "compatible_ops r" and a: "\<And>i. (a i, w i) \<in> r\<^sup>+" and w: "\<And>i. w i \<unrhd> a (Suc i)"
  shows "\<not> terminating_from r (a 0)"
proof
  have ctxt: "compatible_ctxt (r\<^sup>+)"
    using compatible_ops_trancl[OF r] by (simp add: compatible_ops_iff_ctxt)
  have step: "\<exists>z. (y, z) \<in> r\<^sup>+ \<and> z \<unrhd> a (Suc k)" if "y \<unrhd> a k" for y k
  proof -
    from that obtain p where p: "p \<in> poss y" "y |_ p = a k" by (auto simp: supteq_def)
    have "(y, y\<lbrakk>p \<leftarrow> w k\<rbrakk>) \<in> r\<^sup>+"
      using compatible_ctxtD[OF ctxt a p(1)] p by (metis replace_at_subt_at)
    moreover have "y\<lbrakk>p \<leftarrow> w k\<rbrakk> \<unrhd> a (Suc k)"
      using replace_at_supteq[OF p(1)] w supteq_trans by blast
    ultimately show ?thesis by blast
  qed
  assume "terminating_from r (a 0)"
  then have "\<forall>k y. (a 0, y) \<in> r\<^sup>* \<longrightarrow> \<not> y \<unrhd> a k"
  proof (induct rule: terminating_from_induct)
    case (less x)
    show ?case
    proof (intro allI impI notI)
      fix k y assume xy: "(x, y) \<in> r\<^sup>*" and y: "y \<unrhd> a k"
      show False
      proof (cases "x = y")
        case True
        with step[OF y] obtain z where "(x, z) \<in> r\<^sup>+" and z: "z \<unrhd> a (Suc k)" by blast
        then obtain x' where "(x, x') \<in> r" and "(x', z) \<in> r\<^sup>*" by (meson tranclD)
        with less.hyps z show False by blast
      next
        case False
        with xy obtain x' where "(x, x') \<in> r" and "(x', y) \<in> r\<^sup>*" by (meson converse_rtranclE)
        with less.hyps y show False by blast
      qed
    qed
  qed
  then show False by (meson rtrancl.rtrancl_refl supteq_refl)
qed

subsection \<open>Chains\<close>

text \<open>Definition 5.4.8. The book assumes that different occurrences of dependency pairs in a
  sequence have disjoint variables and uses a single substitution for the whole sequence. We
  equivalently give every element of the sequence its own substitution: the sequence
  \<open>(s\<^sub>0, t\<^sub>0)(s\<^sub>1, t\<^sub>1)\<cdots>\<close> of pairs from \<open>P\<close> is an \<open>R\<close>-chain if there are \<open>\<sigma>\<^sub>0, \<sigma>\<^sub>1, \<dots>\<close> with
  \<open>\<sigma>\<^sub>i(t\<^sub>i) \<rightarrow>\<^sup>*\<^sub>R \<sigma>\<^sub>i\<^sub>+\<^sub>1(s\<^sub>i\<^sub>+\<^sub>1)\<close> for all \<open>i\<close>. Here \<open>R\<close> rewrites terms of the extended signature
  through its lifting.\<close>

type_synonym ('f, 'v) dp = "('f dpsym, 'v) term \<times> ('f dpsym, 'v) term"

definition dp_chain :: "('f, 'v) term rel \<Rightarrow> ('f dpsym, 'v) term rel \<Rightarrow> (nat \<Rightarrow> ('f, 'v) dp) \<Rightarrow>
    (nat \<Rightarrow> ('f dpsym, 'v) subst) \<Rightarrow> bool" where
  "dp_chain R P ch \<sigma> \<longleftrightarrow>
    (\<forall>i. ch i \<in> P \<and> (\<sigma> i \<cdot> snd (ch i), \<sigma> (Suc i) \<cdot> fst (ch (Suc i))) \<in> (rstep (lift_trs R))\<^sup>*)"

definition minimal_chain :: "('f, 'v) term rel \<Rightarrow> (nat \<Rightarrow> ('f, 'v) dp) \<Rightarrow>
    (nat \<Rightarrow> ('f dpsym, 'v) subst) \<Rightarrow> bool" where
  "minimal_chain R ch \<sigma> \<longleftrightarrow> (\<forall>i. terminating_from (rstep (lift_trs R)) (\<sigma> i \<cdot> fst (ch i)) \<and>
     terminating_from (rstep (lift_trs R)) (\<sigma> i \<cdot> snd (ch i)))"

lemma dp_chainD:
  assumes "dp_chain R P ch \<sigma>"
  shows "ch i \<in> P" and "(\<sigma> i \<cdot> snd (ch i), \<sigma> (Suc i) \<cdot> fst (ch (Suc i))) \<in> (rstep (lift_trs R))\<^sup>*"
  using assms unfolding dp_chain_def by blast+

text \<open>A term is minimal non-terminating if it does not terminate but all its proper subterms
  do.\<close>

definition minimal_nonterminating :: "('f, 'v) term rel \<Rightarrow> ('f, 'v) term \<Rightarrow> bool" where
  "minimal_nonterminating R t \<longleftrightarrow>
     \<not> terminating_from (rstep R) t \<and> (\<forall>s. t \<rhd> s \<longrightarrow> terminating_from (rstep R) s)"

lemma minimal_nonterminating_Fun:
  "minimal_nonterminating R (Fun f ts) \<longleftrightarrow>
     \<not> terminating_from (rstep R) (Fun f ts) \<and> (\<forall>s \<in> set ts. terminating_from (rstep R) s)"
  unfolding minimal_nonterminating_def Fun_supt_iff
  by (meson supteq_refl terminating_from_supteq)

context TRS
begin

lemma rewrite_rule_lhs: "(l, r) \<in> R \<Longrightarrow> l \<noteq> Var x"
  using rewrite_rules unfolding rewrite_rule_def by auto

lemma rewrite_rule_vars: "(l, r) \<in> R \<Longrightarrow> vars r \<subseteq> vars l"
  using rewrite_rules unfolding rewrite_rule_def by auto

lemma terminating_from_Var: "terminating_from (rstep R) (Var x)"
  unfolding terminating_from_iff_acc
proof (rule accI)
  fix u assume "(u, Var x) \<in> (rstep R)\<inverse>"
  then obtain l r p \<sigma> where "(l, r) \<in> R" "p \<in> poss (Var x :: ('f, 'v) term)" "Var x |_ p = \<sigma> \<cdot> l"
    by (auto elim: rstepE)
  then show "u \<in> Wellfounded.acc ((rstep R)\<inverse>)"
    using rewrite_rule_lhs by (cases l) auto
qed

text \<open>Every non-terminating term contains a minimal non-terminating subterm.\<close>

lemma minimal_nonterminating_subterm:
  assumes "\<not> terminating_from (rstep R) t"
  obtains u where "t \<unrhd> u" and "minimal_nonterminating R u"
  using assms
proof (induct t arbitrary: thesis)
  case (Var x)
  then show ?case using terminating_from_Var by blast
next
  case (Fun f ts)
  show ?case
  proof (cases "\<forall>s \<in> set ts. terminating_from (rstep R) s")
    case True
    with Fun.prems(2) show ?thesis
      by (intro Fun.prems(1)[of "Fun f ts"]) (auto simp: minimal_nonterminating_Fun)
  next
    case False
    then obtain s where s: "s \<in> set ts" and "\<not> terminating_from (rstep R) s" by blast
    with Fun.hyps[OF s] obtain u where "s \<unrhd> u" "minimal_nonterminating R u" by blast
    with s show ?thesis
      by (intro Fun.prems(1)[of u]) (auto intro: supteq_trans supt_imp_supteq)
  qed
qed

text \<open>An infinite reduction from a minimal non-terminating term \<open>f(s\<^sub>1, \<dots>, s\<^sub>n)\<close> first
  reduces the arguments to \<open>\<sigma>(l\<^sub>1), \<dots>, \<sigma>(l\<^sub>n)\<close> and then applies a rule
  \<open>f(l\<^sub>1, \<dots>, l\<^sub>n) \<rightarrow> r\<close> at the root, where \<open>\<sigma>(r)\<close> does not terminate.\<close>

lemma minimal_nonterminating_root_step:
  assumes "minimal_nonterminating R (Fun f ss)"
  obtains ls r \<sigma> where "(Fun f ls, r) \<in> R" and "length ls = length ss"
    and "\<And>i. i < length ss \<Longrightarrow> (ss ! i, \<sigma> \<cdot> ls ! i) \<in> (rstep R)\<^sup>*"
    and "\<not> terminating_from (rstep R) (\<sigma> \<cdot> r)"
proof -
  from assms have nt: "\<not> terminating_from (rstep R) (Fun f ss)"
    and args: "\<forall>s \<in> set ss. terminating_from (rstep R) s"
    by (auto simp: minimal_nonterminating_Fun)
  from args have "terminating_from (arg_step (rstep R)) ss" by (rule terminating_from_arg_step)
  then have "\<exists>ls r \<sigma>. (Fun f ls, r) \<in> R \<and> length ls = length ss \<and>
    (\<forall>i < length ss. (ss ! i, \<sigma> \<cdot> ls ! i) \<in> (rstep R)\<^sup>*) \<and> \<not> terminating_from (rstep R) (\<sigma> \<cdot> r)"
    using nt args
  proof (induct ss rule: terminating_from_induct)
    case (less ss)
    obtain u where step: "(Fun f ss, u) \<in> rstep R" and u: "\<not> terminating_from (rstep R) u"
      using less.prems(1) by (rule not_terminating_from_step)
    from rstep_Fun_cases[OF step] show ?case
    proof
      assume "\<exists>(l, r) \<in> R. \<exists>\<sigma>. \<sigma> \<cdot> l = Fun f ss \<and> u = \<sigma> \<cdot> r"
      then obtain l r \<sigma> where lr: "(l, r) \<in> R" and l: "\<sigma> \<cdot> l = Fun f ss" and "u = \<sigma> \<cdot> r"
        by blast
      moreover from lr l rewrite_rule_lhs obtain ls where "l = Fun f ls" and "ss = map ((\<cdot>) \<sigma>) ls"
        by (cases l) auto
      ultimately show ?thesis using u
        by (intro exI[of _ ls] exI[of _ r] exI[of _ \<sigma>]) auto
    next
      assume "\<exists>i t. i < length ss \<and> (ss ! i, t) \<in> rstep R \<and> u = Fun f (ss[i := t])"
      then obtain i t where i: "i < length ss" and st: "(ss ! i, t) \<in> rstep R"
        and u_eq: "u = Fun f (ss[i := t])" by blast
      have "\<forall>s \<in> set (ss[i := t]). terminating_from (rstep R) s"
        using less.prems(2) terminating_from_step[OF _ st] i
        by (auto dest!: set_update_subset_insert[THEN subsetD] intro: nth_mem)
      from less.hyps(2)[OF arg_step_list_update[OF i st] _ this] u u_eq
      obtain ls r \<sigma> where "(Fun f ls, r) \<in> R" and len: "length ls = length ss"
        and red: "\<forall>j < length ss. (ss[i := t] ! j, \<sigma> \<cdot> ls ! j) \<in> (rstep R)\<^sup>*"
        and "\<not> terminating_from (rstep R) (\<sigma> \<cdot> r)" by auto
      moreover have "(ss ! j, \<sigma> \<cdot> ls ! j) \<in> (rstep R)\<^sup>*" if "j < length ss" for j
        using red[rule_format, OF that] st that
        by (cases "j = i") (auto simp: nth_list_update intro: converse_rtrancl_into_rtrancl)
      ultimately show ?thesis by blast
    qed
  qed
  with that show ?thesis by blast
qed

text \<open>If \<open>\<sigma>(t)\<close> does not terminate but \<open>\<sigma>(x)\<close> does for every variable \<open>x\<close> of \<open>t\<close>, then
  \<open>t\<close> has a subterm \<open>g(u\<^sub>1, \<dots>, u\<^sub>m)\<close> such that \<open>\<sigma>(g(u\<^sub>1, \<dots>, u\<^sub>m))\<close> is minimal
  non-terminating.\<close>

lemma minimal_nonterminating_subst:
  assumes "\<not> terminating_from (rstep R) (\<sigma> \<cdot> t)"
    and "\<And>x. x \<in> vars t \<Longrightarrow> terminating_from (rstep R) (\<sigma> x)"
  obtains g us where "t \<unrhd> Fun g us" and "minimal_nonterminating R (\<sigma> \<cdot> Fun g us)"
  using assms
proof (induct t arbitrary: thesis)
  case (Var x)
  then show ?case by simp
next
  case (Fun g ts)
  show ?case
  proof (cases "\<forall>s \<in> set ts. terminating_from (rstep R) (\<sigma> \<cdot> s)")
    case True
    with Fun.prems(2) show ?thesis
      by (intro Fun.prems(1)[of g ts]) (auto simp: minimal_nonterminating_Fun)
  next
    case False
    then obtain s where s: "s \<in> set ts" and nt: "\<not> terminating_from (rstep R) (\<sigma> \<cdot> s)" by blast
    have vs: "\<And>x. x \<in> vars s \<Longrightarrow> terminating_from (rstep R) (\<sigma> x)"
      using Fun.prems(3) s by auto
    obtain g' us where "s \<unrhd> Fun g' us" and "minimal_nonterminating R (\<sigma> \<cdot> Fun g' us)"
      using Fun.hyps[OF s _ nt vs] by blast
    with s show ?thesis
      by (intro Fun.prems(1)[of g' us]) (auto intro: supteq_trans supt_imp_supteq)
  qed
qed

lemma minimal_nonterminating_defined:
  assumes "minimal_nonterminating R (Fun g us)"
  shows "defined R (g, length us)"
  by (rule minimal_nonterminating_root_step[OF assms]) (auto simp: defined_iff)

lemma terminating_from_Tup:
  assumes "\<forall>s \<in> set ss. terminating_from (rstep R) s"
  shows "terminating_from (rstep (lift_trs R)) (Fun (Tup f) (map lift ss))"
  using assms terminating_from_unmark[of R]
  by (intro terminating_from_root_stable root_stable_Tup rewrite_rule_lhs) auto

text \<open>One step of the construction of a minimal infinite chain: a minimal non-terminating
  term \<open>f(s)\<close> rewrites in its arguments to an instance \<open>\<sigma>(F(l))\<close> of the left-hand side of a
  dependency pair \<open>(F(l), G(u))\<close> whose instance \<open>\<sigma>(g(u))\<close> is again minimal non-terminating.\<close>

lemma minimal_nonterminating_chain_step:
  assumes "minimal_nonterminating R (Fun f ss)"
  obtains st \<theta> g us where "st \<in> DP R"
    and "(Fun (Tup f) (map lift ss), \<theta> \<cdot> fst st) \<in> (rstep (lift_trs R))\<^sup>*"
    and "terminating_from (rstep (lift_trs R)) (\<theta> \<cdot> fst st)"
    and "\<theta> \<cdot> snd st = Fun (Tup g) (map lift us)"
    and "minimal_nonterminating R (Fun g us)"
proof -
  obtain ls r \<sigma> where lr: "(Fun f ls, r) \<in> R" and len: "length ls = length ss"
    and red: "\<And>i. i < length ss \<Longrightarrow> (ss ! i, \<sigma> \<cdot> ls ! i) \<in> (rstep R)\<^sup>*"
    and nt: "\<not> terminating_from (rstep R) (\<sigma> \<cdot> r)"
    using assms by (rule minimal_nonterminating_root_step) blast
  have "\<forall>s \<in> set ss. terminating_from (rstep R) s"
    using assms by (simp add: minimal_nonterminating_Fun)
  then have lterm: "terminating_from (rstep R) (\<sigma> \<cdot> ls ! i)" if "i < length ls" for i
    using terminating_from_rtrancl[OF _ red] len that by (metis nth_mem)
  have "terminating_from (rstep R) (\<sigma> x)" if "x \<in> vars r" for x
  proof -
    from that rewrite_rule_vars[OF lr] have "x \<in> \<Union> (vars ` set ls)" by auto
    then obtain i where i: "i < length ls" and "x \<in> vars (ls ! i)"
      by (metis UN_E in_set_conv_nth)
    then have "\<sigma> \<cdot> ls ! i \<unrhd> \<sigma> \<cdot> Var x" by (intro supteq_subst supteq_Var_vars)
    with lterm[OF i] show ?thesis by (auto intro: terminating_from_supteq)
  qed
  with nt obtain g us where sub: "r \<unrhd> Fun g us"
    and min: "minimal_nonterminating R (\<sigma> \<cdot> Fun g us)"
    by (rule minimal_nonterminating_subst)
  let ?st = "(Fun (Tup f) (map lift ls), Fun (Tup g) (map lift us))"
  let ?\<theta> = "lift \<circ> \<sigma>"
  have "?st \<in> DP R"
    using lr sub minimal_nonterminating_defined[of g "map ((\<cdot>) \<sigma>) us"] min by (intro DPI) auto
  moreover have "(Fun (Tup f) (map lift ss), ?\<theta> \<cdot> fst ?st) \<in> (rstep (lift_trs R))\<^sup>*"
    using red len by (auto simp: lift_subst_apply[symmetric] intro!: rtrancl_rstep_args rtrancl_rstep_fmap)
  moreover have "?\<theta> \<cdot> fst ?st = Fun (Tup f) (map lift (map ((\<cdot>) \<sigma>) ls))"
    by (simp add: lift_subst_apply)
  moreover have "terminating_from (rstep (lift_trs R)) (Fun (Tup f) (map lift (map ((\<cdot>) \<sigma>) ls)))"
    using lterm by (intro terminating_from_Tup) (auto simp: in_set_conv_nth)
  moreover have "?\<theta> \<cdot> snd ?st = Fun (Tup g) (map lift (map ((\<cdot>) \<sigma>) us))"
    by (simp add: lift_subst_apply)
  moreover have "minimal_nonterminating R (Fun g (map ((\<cdot>) \<sigma>) us))" using min by simp
  ultimately show ?thesis using that by metis
qed

text \<open>Theorem 5.4.9, first part: if \<open>R\<close> does not terminate, there is a minimal infinite
  \<open>R\<close>-chain. The chain is built by iterating the previous lemma, starting from a minimal
  non-terminating subterm of a non-terminating term.\<close>

theorem nonterminating_minimal_chain:
  assumes "\<not> is_terminating"
  obtains ch \<sigma> where "dp_chain R (DP R) ch \<sigma>" and "minimal_chain R ch \<sigma>"
proof -
  from assms obtain t where "\<not> terminating_from (rstep R) t"
    by (auto simp: is_terminating_iff_terminating_from)
  then obtain u where min: "minimal_nonterminating R u" by (rule minimal_nonterminating_subterm)
  then obtain f ss where u: "u = Fun f ss"
    using terminating_from_Var by (cases u) (auto simp: minimal_nonterminating_def)
  define P where "P = (\<lambda>(n :: nat) (x :: ('f, 'v) dp \<times> ('f dpsym, 'v) subst).
    fst x \<in> DP R \<and> terminating_from (rstep (lift_trs R)) (snd x \<cdot> fst (fst x)) \<and>
    (\<exists>g us. snd x \<cdot> snd (fst x) = Fun (Tup g) (map lift us) \<and>
      minimal_nonterminating R (Fun g us)))"
  define Q where "Q = (\<lambda>(n :: nat) (x :: ('f, 'v) dp \<times> ('f dpsym, 'v) subst)
    (y :: ('f, 'v) dp \<times> ('f dpsym, 'v) subst).
    (snd x \<cdot> snd (fst x), snd y \<cdot> fst (fst y)) \<in> (rstep (lift_trs R))\<^sup>*)"
  have "\<exists>x. P 0 x"
  proof -
    from min[unfolded u] obtain st \<theta> g us where "st \<in> DP R"
      and "terminating_from (rstep (lift_trs R)) (\<theta> \<cdot> fst st)"
      and "\<theta> \<cdot> snd st = Fun (Tup g) (map lift us)" and "minimal_nonterminating R (Fun g us)"
      by (rule minimal_nonterminating_chain_step)
    then show ?thesis unfolding P_def by (intro exI[of _ "(st, \<theta>)"]) auto
  qed
  moreover have "\<exists>y. P (Suc n) y \<and> Q n x y" if "P n x" for n x
  proof -
    from that obtain g us where snd: "snd x \<cdot> snd (fst x) = Fun (Tup g) (map lift us)"
      and min: "minimal_nonterminating R (Fun g us)"
      unfolding P_def by blast
    from min obtain st \<theta> g' us' where "st \<in> DP R"
      and "(Fun (Tup g) (map lift us), \<theta> \<cdot> fst st) \<in> (rstep (lift_trs R))\<^sup>*"
      and "terminating_from (rstep (lift_trs R)) (\<theta> \<cdot> fst st)"
      and "\<theta> \<cdot> snd st = Fun (Tup g') (map lift us')" and "minimal_nonterminating R (Fun g' us')"
      by (rule minimal_nonterminating_chain_step)
    then show ?thesis unfolding P_def Q_def snd by (intro exI[of _ "(st, \<theta>)"]) auto
  qed
  ultimately obtain X where X: "\<And>n. P n (X n) \<and> Q n (X n) (X (Suc n))"
    using dependent_nat_choice[of P Q] by blast
  define ch where "ch = fst \<circ> X"
  define \<sigma> where "\<sigma> = snd \<circ> X"
  have "dp_chain R (DP R) ch \<sigma>"
    unfolding dp_chain_def ch_def \<sigma>_def using X unfolding P_def Q_def by auto
  moreover have "minimal_chain R ch \<sigma>"
    unfolding minimal_chain_def
  proof
    fix n
    obtain st \<theta> where Xn: "X n = (st, \<theta>)" by (cases "X n")
    with X[of n] obtain g us where "terminating_from (rstep (lift_trs R)) (\<theta> \<cdot> fst st)"
      and snd: "\<theta> \<cdot> snd st = Fun (Tup g) (map lift us)"
      and "minimal_nonterminating R (Fun g us)" unfolding P_def by auto
    moreover from this(3) have "terminating_from (rstep (lift_trs R)) (\<theta> \<cdot> snd st)"
      unfolding snd by (intro terminating_from_Tup) (simp add: minimal_nonterminating_Fun)
    ultimately show "terminating_from (rstep (lift_trs R)) (\<sigma> n \<cdot> fst (ch n)) \<and>
      terminating_from (rstep (lift_trs R)) (\<sigma> n \<cdot> snd (ch n))"
      by (simp add: ch_def \<sigma>_def Xn)
  qed
  ultimately show ?thesis using that by blast
qed

text \<open>Theorem 5.4.9, second part: an infinite chain yields an infinite reduction. Erasing the
  marks, every \<open>\<sigma>\<^sub>i(F\<^sub>i(s\<^sub>i))\<close> becomes an instance \<open>a\<^sub>i\<close> of a left-hand side, which rewrites at
  the root to a term containing \<open>\<sigma>\<^sub>i(g(t\<^sub>i)) \<rightarrow>\<^sup>* a\<^sub>i\<^sub>+\<^sub>1\<close>.\<close>

theorem chain_imp_nonterminating:
  assumes chain: "dp_chain R (DP R) ch \<theta>"
  shows "\<not> is_terminating"
proof -
  define a where "a i = fmap unmark (\<theta> i \<cdot> fst (ch i))" for i
  have "\<exists>w. (a i, w) \<in> (rstep R)\<^sup>+ \<and> w \<unrhd> a (Suc i)" for i
  proof -
    obtain s t where ch: "ch i = (s, t)" by (cases "ch i")
    with dp_chainD(1)[OF chain, of i] obtain f ss r g ts where s: "s = Fun (Tup f) (map lift ss)"
      and t: "t = Fun (Tup g) (map lift ts)" and lr: "(Fun f ss, r) \<in> R" and sub: "r \<unrhd> Fun g ts"
      by (auto elim: DPE)
    define \<tau> where "\<tau> = fmap unmark \<circ> \<theta> i"
    have ai: "a i = \<tau> \<cdot> Fun f ss"
      by (simp add: a_def ch s \<tau>_def fmap_subst_apply comp_def)
    have root: "(a i, \<tau> \<cdot> r) \<in> rstep R"
      unfolding ai using lr by (intro rstepI[where p = "[]" and \<sigma> = \<tau>]) auto
    have red: "(\<tau> \<cdot> Fun g ts, a (Suc i)) \<in> (rstep R)\<^sup>*"
      using rtrancl_rstep_fmap[OF dp_chainD(2)[OF chain, of i], of unmark]
      by (simp add: a_def ch t \<tau>_def fmap_subst_apply comp_def)
    from supteq_subst[OF sub, of \<tau>] obtain p where p: "p \<in> poss (\<tau> \<cdot> r)"
      and pt: "(\<tau> \<cdot> r) |_ p = \<tau> \<cdot> Fun g ts" by (auto simp: supteq_def)
    have "((\<tau> \<cdot> r)\<lbrakk>p \<leftarrow> \<tau> \<cdot> Fun g ts\<rbrakk>, (\<tau> \<cdot> r)\<lbrakk>p \<leftarrow> a (Suc i)\<rbrakk>) \<in> (rstep R)\<^sup>*"
      using compatible_ctxtD[OF compatible_ops_iff_ctxt[THEN iffD1,
          OF compatible_ops_rtrancl[OF compatible_ops_rstep]] red p] .
    then have "(\<tau> \<cdot> r, (\<tau> \<cdot> r)\<lbrakk>p \<leftarrow> a (Suc i)\<rbrakk>) \<in> (rstep R)\<^sup>*"
      using p pt by (metis replace_at_subt_at)
    with root have "(a i, (\<tau> \<cdot> r)\<lbrakk>p \<leftarrow> a (Suc i)\<rbrakk>) \<in> (rstep R)\<^sup>+" by auto
    moreover have "(\<tau> \<cdot> r)\<lbrakk>p \<leftarrow> a (Suc i)\<rbrakk> \<unrhd> a (Suc i)" using p by (rule replace_at_supteq)
    ultimately show ?thesis by blast
  qed
  then obtain w where "\<And>i. (a i, w i) \<in> (rstep R)\<^sup>+" and "\<And>i. w i \<unrhd> a (Suc i)" by metis
  from nonterminating_trancl_supteq[of "rstep R" a w, OF compatible_ops_rstep this] show ?thesis
    by (auto simp: is_terminating_iff_terminating_from)
qed

text \<open>Theorem 5.4.9.\<close>

theorem terminating_iff_no_chain: "is_terminating \<longleftrightarrow> (\<nexists>ch \<sigma>. dp_chain R (DP R) ch \<sigma>)"
  using nonterminating_minimal_chain chain_imp_nonterminating by metis

end

subsection \<open>Projecting away the tuple symbols\<close>

text \<open>For the proof of Theorem 5.4.10 we consider the TRS \<open>R' = R \<union> DP(R)\<close>. The book
  writes \<open>[s]\<close> for the term obtained from \<open>s\<close> by replacing every subterm with a tuple symbol
  at its root by a variable \<open>z\<close>; this is \<open>proj z s\<close>. The maximal subterms of \<open>s\<close> with a tuple
  symbol at the root are listed by \<open>tsubs s\<close>.\<close>

fun proj :: "'v \<Rightarrow> ('f dpsym, 'v) term \<Rightarrow> ('f, 'v) term" where
  "proj z (Var x) = Var x"
| "proj z (Fun (Sym f) ts) = Fun f (map (proj z) ts)"
| "proj z (Fun (Tup f) ts) = Var z"

fun tsubs :: "('f dpsym, 'v) term \<Rightarrow> ('f dpsym, 'v) term list" where
  "tsubs (Var x) = []"
| "tsubs (Fun (Sym f) ts) = concat (map tsubs ts)"
| "tsubs (Fun (Tup f) ts) = [Fun (Tup f) ts]"

lemma proj_subst_lift: "proj z (\<sigma> \<cdot> lift t) = (proj z \<circ> \<sigma>) \<cdot> t"
  by (induct t) auto

lemma tsubs_subst_lift: "set (tsubs (\<sigma> \<cdot> lift t)) = (\<Union>x \<in> vars t. set (tsubs (\<sigma> x)))"
  by (induct t) auto

lemma vars_supteq: "s \<unrhd> t \<Longrightarrow> vars t \<subseteq> vars s"
proof (induct s)
  case (Fun f ss)
  then show ?case
    by (auto simp: supteq_iff_supt_or_eq Fun_supt_iff)
qed simp

lemma tsubs_supteq: "t \<in> set (tsubs u) \<Longrightarrow> u \<unrhd> t"
proof (induct u rule: tsubs.induct)
  case (2 f ts)
  then obtain s where "s \<in> set ts" and "t \<in> set (tsubs s)" by auto
  with 2 show ?case by (meson Fun_supt supt_imp_supteq supteq_trans)
qed auto

lemma rstep_arg:
  assumes "i < length ss" and "(ss ! i, t) \<in> rstep E"
  shows "(Fun f ss, Fun f (ss[i := t])) \<in> rstep E"
proof -
  from assms(2) obtain l r p \<sigma> where "(l, r) \<in> E" "p \<in> poss (ss ! i)" "ss ! i |_ p = \<sigma> \<cdot> l"
    and "t = (ss ! i)\<lbrakk>p \<leftarrow> \<sigma> \<cdot> r\<rbrakk>" by (rule rstepE)
  with assms(1) show ?thesis by (intro rstepI[where p = "i # p"]) auto
qed

lemma mset_concat_map_nth:
  assumes "i < length xs"
  shows "mset (concat (map g xs)) = mset (concat (map g (take i xs))) + mset (g (xs ! i)) +
    mset (concat (map g (drop (Suc i) xs)))"
proof -
  have "xs = take i xs @ xs ! i # drop (Suc i) xs" using assms by (rule id_take_nth_drop)
  then show ?thesis by (metis (no_types) concat.simps(2) concat_append list.simps(9) map_append
      mset_append union_assoc)
qed

context TRS
begin

lemma lift_trsE:
  assumes "(l, r) \<in> lift_trs R"
  obtains l0 r0 where "(l0, r0) \<in> R" and "l = lift l0" and "r = lift r0"
  using assms unfolding fmap_trs_def by force

text \<open>\<open>R' = R \<union> DP(R)\<close> is again a TRS.\<close>

lemma TRS_dp_ext: "TRS (lift_trs R \<union> DP R)"
proof
  fix \<rho> assume "\<rho> \<in> lift_trs R \<union> DP R"
  then show "rewrite_rule \<rho>"
  proof
    assume "\<rho> \<in> lift_trs R"
    then obtain l0 r0 where lr: "(l0, r0) \<in> R" and "\<rho> = (lift l0, lift r0)"
      by (cases \<rho>) (auto elim: lift_trsE)
    moreover obtain f ls where "l0 = Fun f ls" using rewrite_rule_lhs[OF lr] by (cases l0) auto
    ultimately show ?thesis
      using rewrite_rule_vars[OF lr] unfolding rewrite_rule_def by auto
  next
    assume "\<rho> \<in> DP R"
    then obtain f ss r g ts where "\<rho> = (Fun (Tup f) (map lift ss), Fun (Tup g) (map lift ts))"
      and lr: "(Fun f ss, r) \<in> R" and "r \<unrhd> Fun g ts"
      by (cases \<rho>) (auto elim: DPE)
    moreover from this(3) have "vars (Fun g ts) \<subseteq> vars r"
      by (rule vars_supteq)
    ultimately show ?thesis
      using rewrite_rule_vars[OF lr] unfolding rewrite_rule_def by auto
  qed
qed

abbreviation dp_ext :: "('f dpsym, 'v) term rel" where
  "dp_ext \<equiv> lift_trs R \<union> DP R"

lemma dp_ext_lhs_not_Var: "(l, r) \<in> dp_ext \<Longrightarrow> l \<noteq> Var x"
  using TRS.rewrite_rule_lhs[OF TRS_dp_ext] .

lemma dp_ext_Sym_root:
  assumes "(l, r) \<in> dp_ext" and "l = Fun (Sym f) ls"
  obtains l0 r0 where "(l0, r0) \<in> R" and "l = lift l0" and "r = lift r0"
  using assms by (auto elim!: lift_trsE DPE)

lemma dp_ext_Tup_root:
  assumes "(l, r) \<in> dp_ext" and "l = Fun (Tup f) ls"
  obtains g rs where "r = Fun (Tup g) rs"
proof -
  have "(l, r) \<notin> lift_trs R"
  proof
    assume "(l, r) \<in> lift_trs R"
    then obtain l0 r0 where "(l0, r0) \<in> R" "l = lift l0" by (rule lift_trsE)
    with assms(2) rewrite_rule_lhs show False by (cases l0) auto
  qed
  with assms(1) have "(l, r) \<in> DP R" by blast
  then show ?thesis using that by (auto elim: DPE)
qed

text \<open>A step of \<open>R'\<close> either is an \<open>R\<close>-step on the projection that creates no new subterms
  with a tuple symbol at the root, or leaves the projection unchanged and rewrites exactly one
  of these subterms.\<close>

lemma proj_tsubs_step:
  assumes "(u, v) \<in> rstep dp_ext"
  shows "(proj z u, proj z v) \<in> rstep R \<and> set (tsubs v) \<subseteq> set (tsubs u) \<or>
    proj z u = proj z v \<and> (\<exists>M t t'. mset (tsubs u) = add_mset t M \<and>
      mset (tsubs v) = add_mset t' M \<and> (t, t') \<in> rstep dp_ext)"
proof -
  from assms obtain l r p \<sigma> where lr: "(l, r) \<in> dp_ext" and p: "p \<in> poss u" and l: "u |_ p = \<sigma> \<cdot> l"
    and v: "v = u\<lbrakk>p \<leftarrow> \<sigma> \<cdot> r\<rbrakk>" by (rule rstepE)
  from p l show ?thesis unfolding v
  proof (induct u arbitrary: p)
    case (Var x)
    then have "\<sigma> \<cdot> l = Var x" by (cases p) auto
    with dp_ext_lhs_not_Var[OF lr] show ?case by (cases l) auto
  next
    case (Fun h ts)
    show ?case
    proof (cases h)
      case (Tup f)
      have "\<exists>g ts'. (Fun h ts)\<lbrakk>p \<leftarrow> \<sigma> \<cdot> r\<rbrakk> = Fun (Tup g) ts'"
      proof (cases p)
        case Nil
        with Fun.prems Tup have "\<sigma> \<cdot> l = Fun (Tup f) ts" by simp
        with dp_ext_lhs_not_Var[OF lr] obtain ls where "l = Fun (Tup f) ls" by (cases l) auto
        with lr obtain g rs where "r = Fun (Tup g) rs" by (rule dp_ext_Tup_root)
        with Nil show ?thesis by auto
      qed (simp add: Tup)
      then obtain g ts' where v: "(Fun h ts)\<lbrakk>p \<leftarrow> \<sigma> \<cdot> r\<rbrakk> = Fun (Tup g) ts'" by blast
      have "(Fun h ts, (Fun h ts)\<lbrakk>p \<leftarrow> \<sigma> \<cdot> r\<rbrakk>) \<in> rstep dp_ext"
        using lr Fun.prems by (auto intro: rstepI)
      then show ?thesis using Tup v by auto
    next
      case (Sym f)
      show ?thesis
      proof (cases p)
        case Nil
        with Fun.prems Sym have l': "\<sigma> \<cdot> l = Fun (Sym f) ts" by simp
        with dp_ext_lhs_not_Var[OF lr] obtain ls where "l = Fun (Sym f) ls" by (cases l) auto
        with lr obtain l0 r0 where lr0: "(l0, r0) \<in> R" and l0: "l = lift l0" and r0: "r = lift r0"
          by (rule dp_ext_Sym_root)
        have "(proj z (Fun h ts), proj z (\<sigma> \<cdot> r)) \<in> rstep R"
          using lr0 l' unfolding l0 r0
          by (intro rstepI[where p = "[]" and \<sigma> = "proj z \<circ> \<sigma>"]) (auto simp: proj_subst_lift[symmetric] Sym)
        moreover have "set (tsubs (\<sigma> \<cdot> r)) \<subseteq> set (tsubs (Fun h ts))"
        proof -
          have "set (tsubs (Fun h ts)) = (\<Union>x \<in> vars l0. set (tsubs (\<sigma> x)))"
            using l' Sym unfolding l0 by (metis tsubs_subst_lift)
          then show ?thesis
            using rewrite_rule_vars[OF lr0] unfolding r0 tsubs_subst_lift by auto
        qed
        ultimately show ?thesis using Nil by simp
      next
        case (Cons i q)
        with Fun.prems have i: "i < length ts" and q: "q \<in> poss (ts ! i)" and lq: "ts ! i |_ q = \<sigma> \<cdot> l"
          by auto
        let ?v = "(ts ! i)\<lbrakk>q \<leftarrow> \<sigma> \<cdot> r\<rbrakk>"
        have v: "(Fun h ts)\<lbrakk>p \<leftarrow> \<sigma> \<cdot> r\<rbrakk> = Fun (Sym f) (ts[i := ?v])" using Cons Sym by simp
        from Fun.hyps[OF nth_mem[OF i] q lq] show ?thesis
        proof
          assume "(proj z (ts ! i), proj z ?v) \<in> rstep R \<and> set (tsubs ?v) \<subseteq> set (tsubs (ts ! i))"
          then have step: "(proj z (ts ! i), proj z ?v) \<in> rstep R"
            and sub: "set (tsubs ?v) \<subseteq> set (tsubs (ts ! i))" by blast+
          have "(Fun f (map (proj z) ts), Fun f ((map (proj z) ts)[i := proj z ?v])) \<in> rstep R"
            using rstep_arg[of i "map (proj z) ts" "proj z ?v" R f] i step by simp
          moreover have "set (tsubs (Fun (Sym f) (ts[i := ?v]))) \<subseteq> set (tsubs (Fun h ts))"
            using sub i Sym by (auto dest!: set_update_subset_insert[THEN subsetD] intro: nth_mem)
          ultimately show ?thesis using v Sym by (simp add: map_update)
        next
          assume "proj z (ts ! i) = proj z ?v \<and> (\<exists>M t t'. mset (tsubs (ts ! i)) = add_mset t M \<and>
            mset (tsubs ?v) = add_mset t' M \<and> (t, t') \<in> rstep dp_ext)"
          then obtain M t t' where eq: "proj z (ts ! i) = proj z ?v"
            and M: "mset (tsubs (ts ! i)) = add_mset t M" and M': "mset (tsubs ?v) = add_mset t' M"
            and tt': "(t, t') \<in> rstep dp_ext" by blast
          let ?N = "mset (concat (map tsubs (take i ts))) + M +
            mset (concat (map tsubs (drop (Suc i) ts)))"
          have "proj z (Fun h ts) = proj z (Fun (Sym f) (ts[i := ?v]))"
            using eq Sym i by simp (metis list_update_id map_update)
          moreover have "mset (tsubs (Fun h ts)) = add_mset t ?N"
            using mset_concat_map_nth[OF i, of tsubs] M Sym by simp
          moreover have "mset (tsubs (Fun (Sym f) (ts[i := ?v]))) = add_mset t' ?N"
            using mset_concat_map_nth[of i "ts[i := ?v]" tsubs] M' i by simp
          ultimately show ?thesis using v tt' by metis
        qed
      qed
    qed
  qed
qed

text \<open>If \<open>R\<close> terminates, a term terminates w.r.t.\ \<open>R'\<close> as soon as its maximal subterms with
  a tuple symbol at the root do. By the previous lemma, every step either reduces the
  projection w.r.t.\ \<open>R\<close>, or keeps it and replaces one of these subterms by a reduct; so we
  argue by induction on the projection w.r.t.\ \<open>\<rightarrow>\<^sub>R\<close> and then on the multiset of these
  subterms w.r.t.\ the multiset extension of \<open>\<rightarrow>\<^sub>R\<^sub>'\<close> restricted to terminating terms.\<close>

lemma wf_terminating_part: "wf {(t', t). (t, t') \<in> r \<and> terminating_from r t}"
proof -
  have "t \<in> Wellfounded.acc {(t', t). (t, t') \<in> r \<and> terminating_from r t}" for t
  proof (cases "terminating_from r t")
    case True
    then have "t \<in> Wellfounded.acc (r\<inverse>)" by (simp add: terminating_from_iff_acc)
    moreover have "{(t', t). (t, t') \<in> r \<and> terminating_from r t} \<subseteq> r\<inverse>" by auto
    ultimately show ?thesis using acc_subset by blast
  next
    case False
    then show ?thesis by (auto intro: accI)
  qed
  then show ?thesis by (simp add: wf_iff_acc)
qed

lemma terminating_from_tsubs:
  assumes "is_terminating"
    and "\<forall>t \<in> set (tsubs u). terminating_from (rstep dp_ext) t"
  shows "terminating_from (rstep dp_ext) u"
proof -
  let ?T = "terminating_from (rstep dp_ext)"
  define z :: 'v where "z = undefined"
  define Rel where "Rel = {(t', t). (t, t') \<in> rstep dp_ext \<and> ?T t}"
  have wf: "wf (mult Rel)" unfolding Rel_def by (intro wf_mult wf_terminating_part)
  have "\<forall>u. proj z u = a \<longrightarrow> (\<forall>t \<in> set (tsubs u). ?T t) \<longrightarrow> ?T u"
    if "terminating_from (rstep R) a" for a
    using that
  proof (induct a rule: terminating_from_induct)
    case (less a)
    note outer = less.hyps(2)
    have "\<forall>u. mset (tsubs u) = N \<longrightarrow> proj z u = a \<longrightarrow> (\<forall>t \<in> set (tsubs u). ?T t) \<longrightarrow> ?T u" for N
      using wf
    proof (induct N rule: wf_induct_rule)
      case (less N)
      show ?case
      proof (intro allI impI)
        fix u assume N: "mset (tsubs u) = N" and a: "proj z u = a"
          and ts: "\<forall>t \<in> set (tsubs u). ?T t"
        show "?T u" unfolding terminating_from_iff_acc
        proof (rule accI)
          fix v assume "(v, u) \<in> (rstep dp_ext)\<inverse>"
          then have uv: "(u, v) \<in> rstep dp_ext" by simp
          from proj_tsubs_step[OF uv, of z] have "?T v"
          proof
            assume "(proj z u, proj z v) \<in> rstep R \<and> set (tsubs v) \<subseteq> set (tsubs u)"
            with outer a ts show ?thesis by blast
          next
            assume "proj z u = proj z v \<and> (\<exists>M t t'. mset (tsubs u) = add_mset t M \<and>
              mset (tsubs v) = add_mset t' M \<and> (t, t') \<in> rstep dp_ext)"
            then obtain M t t' where eq: "proj z u = proj z v" and M: "mset (tsubs u) = add_mset t M"
              and M': "mset (tsubs v) = add_mset t' M" and tt': "(t, t') \<in> rstep dp_ext" by blast
            have "t \<in> set (tsubs u)" using M by (metis set_mset_mset union_single_eq_member)
            with ts have Tt: "?T t" by blast
            then have "(t', t) \<in> Rel" using tt' by (simp add: Rel_def)
            then have "(mset (tsubs v), N) \<in> mult Rel"
              unfolding N[symmetric] M M'
              using one_step_implies_mult[of "{#t#}" "{#t'#}" Rel M] by (simp add: add.commute)
            moreover have "?T s" if "s \<in> set (tsubs v)" for s
            proof (cases "s = t'")
              case True
              with Tt tt' show ?thesis by (blast intro: terminating_from_step)
            next
              case False
              with that M' have "s \<in># M" by (metis insert_iff set_mset_add_mset_insert set_mset_mset)
              then have "s \<in> set (tsubs u)" by (metis M set_mset_mset insert_iff set_mset_add_mset_insert)
              with ts show ?thesis by blast
            qed
            ultimately show ?thesis using less.hyps[of "mset (tsubs v)"] eq a by auto
          qed
          then show "v \<in> Wellfounded.acc ((rstep dp_ext)\<inverse>)" by (simp add: terminating_from_iff_acc)
        qed
      qed
    qed
    then show ?case by blast
  qed
  moreover have "terminating_from (rstep R) (proj z u)"
    using assms(1) by (simp add: is_terminating_iff_terminating_from)
  ultimately show ?thesis using assms(2) by blast
qed

lemma dp_ext_Tup_root_DP:
  assumes "(l, r) \<in> dp_ext" and "l = Fun (Tup f) ls"
  shows "(l, r) \<in> DP R"
proof -
  have "(l, r) \<notin> lift_trs R"
  proof
    assume "(l, r) \<in> lift_trs R"
    then obtain l0 r0 where "(l0, r0) \<in> R" "l = lift l0" by (rule lift_trsE)
    with assms(2) rewrite_rule_lhs show False by (cases l0) auto
  qed
  with assms(1) show ?thesis by blast
qed

lemma subst_lift_proj:
  assumes "\<theta> \<cdot> Fun h (map lift xs) = Fun h as"
  shows "(lift \<circ> proj z \<circ> \<theta>) \<cdot> Fun h (map lift xs) = Fun h (map (lift \<circ> proj z) as)"
proof -
  have "(lift \<circ> proj z \<circ> \<theta>) \<cdot> lift x = lift (proj z (\<theta> \<cdot> lift x))" for x
    by (simp add: proj_subst_lift lift_subst_apply comp_assoc)
  with assms show ?thesis by auto
qed

lemma rtrancl_proj:
  assumes "(u, v) \<in> (rstep dp_ext)\<^sup>*"
  shows "(proj z u, proj z v) \<in> (rstep R)\<^sup>*"
  using assms
proof (induct rule: rtrancl_induct)
  case (step v w)
  from proj_tsubs_step[OF step(2), of z] step(3) show ?case by auto
qed simp

text \<open>One step of the construction in the proof of Theorem 5.4.10: a minimal non-terminating
  term (w.r.t.\ \<open>R'\<close>) with a tuple symbol at the root rewrites in its arguments to an instance
  \<open>\<theta>(s)\<close> of a dependency pair \<open>(s, t)\<close> such that \<open>\<theta>(t)\<close> is again minimal non-terminating. That
  the arguments of \<open>\<theta>(t)\<close> terminate follows from \<open>terminating_from_tsubs\<close>, since their
  subterms with a tuple symbol at the root occur in the terminating arguments of \<open>\<theta>(s)\<close>.\<close>

lemma minimal_nonterminating_Tup_step:
  assumes R: "is_terminating" and min: "minimal_nonterminating dp_ext (Fun (Tup f) as)"
  obtains st \<theta> bs g cs where "st \<in> DP R" and "\<theta> \<cdot> fst st = Fun (Tup f) bs"
    and "length bs = length as" and "\<And>i. i < length as \<Longrightarrow> (as ! i, bs ! i) \<in> (rstep dp_ext)\<^sup>*"
    and "\<theta> \<cdot> snd st = Fun (Tup g) cs" and "minimal_nonterminating dp_ext (Fun (Tup g) cs)"
proof -
  interpret E: TRS dp_ext by (rule TRS_dp_ext)
  let ?T = "terminating_from (rstep dp_ext)"
  obtain ls r \<sigma> where lr: "(Fun (Tup f) ls, r) \<in> dp_ext" and len: "length ls = length as"
    and red: "\<And>i. i < length as \<Longrightarrow> (as ! i, \<sigma> \<cdot> ls ! i) \<in> (rstep dp_ext)\<^sup>*"
    and nt: "\<not> ?T (\<sigma> \<cdot> r)"
    using min by (rule E.minimal_nonterminating_root_step) blast
  from dp_ext_Tup_root_DP[OF lr refl] have dp: "(Fun (Tup f) ls, r) \<in> DP R" .
  then obtain ls0 r0 g us where ls: "ls = map lift ls0" and r: "r = Fun (Tup g) (map lift us)"
    and lr0: "(Fun f ls0, r0) \<in> R" and sub: "r0 \<unrhd> Fun g us"
    by (auto elim!: DPE)
  have args: "\<forall>s \<in> set as. ?T s" using min by (simp add: minimal_nonterminating_Fun)
  then have lterm: "?T (\<sigma> \<cdot> ls ! i)" if "i < length ls" for i
    using terminating_from_rtrancl[OF _ red] len that by (metis nth_mem)
  have "?T (\<sigma> \<cdot> lift u)" if u: "u \<in> set us" for u
  proof (rule terminating_from_tsubs[OF R], intro ballI)
    fix t assume "t \<in> set (tsubs (\<sigma> \<cdot> lift u))"
    then obtain x where x: "x \<in> vars u" and t: "t \<in> set (tsubs (\<sigma> x))"
      unfolding tsubs_subst_lift by blast
    have "vars u \<subseteq> vars r0"
      using vars_supteq[OF sub] u by auto
    with x rewrite_rule_vars[OF lr0] have "x \<in> \<Union> (vars ` set ls0)" by auto
    then obtain i where i: "i < length ls0" and "x \<in> vars (ls0 ! i)"
      by (metis UN_E in_set_conv_nth)
    then have "\<sigma> \<cdot> ls ! i \<unrhd> \<sigma> \<cdot> Var x"
      using supteq_subst[OF supteq_Var_vars[of x "lift (ls0 ! i)"], of \<sigma>] by (simp add: ls)
    then have "\<sigma> \<cdot> ls ! i \<unrhd> t" using tsubs_supteq[OF t] by (auto intro: supteq_trans)
    with lterm i ls show "?T t" by (auto intro: terminating_from_supteq)
  qed
  then have "\<forall>s \<in> set (map (\<lambda>u. \<sigma> \<cdot> lift u) us). ?T s" by auto
  with nt have "minimal_nonterminating dp_ext (Fun (Tup g) (map (\<lambda>u. \<sigma> \<cdot> lift u) us))"
    by (simp add: minimal_nonterminating_Fun r comp_def)
  moreover have "\<sigma> \<cdot> fst (Fun (Tup f) ls, r) = Fun (Tup f) (map ((\<cdot>) \<sigma>) ls)" by simp
  moreover have "\<sigma> \<cdot> snd (Fun (Tup f) ls, r) = Fun (Tup g) (map (\<lambda>u. \<sigma> \<cdot> lift u) us)"
    by (simp add: r)
  ultimately show ?thesis
    using that[OF dp, of \<sigma> "map ((\<cdot>) \<sigma>) ls" g "map (\<lambda>u. \<sigma> \<cdot> lift u) us"] len red by simp
qed

lemma terminating_from_Tup_dp_ext:
  assumes R: "is_terminating" and args: "\<forall>s \<in> set as. terminating_from (rstep dp_ext) s"
  shows "terminating_from (rstep dp_ext) (Fun (Tup f) as)"
proof (rule ccontr)
  assume "\<not> terminating_from (rstep dp_ext) (Fun (Tup f) as)"
  with args have min: "minimal_nonterminating dp_ext (Fun (Tup f) as)"
    by (simp add: minimal_nonterminating_Fun)
  define z :: 'v where "z = undefined"
  define P where "P = (\<lambda>(n :: nat) (x :: ('f, 'v) dp \<times> ('f dpsym, 'v) subst).
    fst x \<in> DP R \<and> (\<exists>g cs. snd x \<cdot> snd (fst x) = Fun (Tup g) cs \<and>
      minimal_nonterminating dp_ext (Fun (Tup g) cs)))"
  define Q where "Q = (\<lambda>(n :: nat) (x :: ('f, 'v) dp \<times> ('f dpsym, 'v) subst)
    (y :: ('f, 'v) dp \<times> ('f dpsym, 'v) subst). \<exists>g cs bs.
    snd x \<cdot> snd (fst x) = Fun (Tup g) cs \<and> snd y \<cdot> fst (fst y) = Fun (Tup g) bs \<and>
    length bs = length cs \<and> (\<forall>i < length cs. (cs ! i, bs ! i) \<in> (rstep dp_ext)\<^sup>*))"
  have "\<exists>x. P 0 x"
  proof -
    from R min obtain st \<theta> g cs where "st \<in> DP R"
      and "\<theta> \<cdot> snd st = Fun (Tup g) cs" and "minimal_nonterminating dp_ext (Fun (Tup g) cs)"
      by (rule minimal_nonterminating_Tup_step)
    then show ?thesis unfolding P_def by (intro exI[of _ "(st, \<theta>)"]) auto
  qed
  moreover have "\<exists>y. P (Suc n) y \<and> Q n x y" if "P n x" for n x
  proof -
    from that obtain g cs where snd: "snd x \<cdot> snd (fst x) = Fun (Tup g) cs"
      and min: "minimal_nonterminating dp_ext (Fun (Tup g) cs)"
      unfolding P_def by blast
    from R min obtain st \<theta> bs g' cs' where "st \<in> DP R" and "\<theta> \<cdot> fst st = Fun (Tup g) bs"
      and "length bs = length cs" and "\<And>i. i < length cs \<Longrightarrow> (cs ! i, bs ! i) \<in> (rstep dp_ext)\<^sup>*"
      and "\<theta> \<cdot> snd st = Fun (Tup g') cs'" and "minimal_nonterminating dp_ext (Fun (Tup g') cs')"
      by (rule minimal_nonterminating_Tup_step) blast
    then show ?thesis unfolding P_def Q_def using snd by (intro exI[of _ "(st, \<theta>)"]) auto
  qed
  ultimately obtain X where X: "\<And>n. P n (X n) \<and> Q n (X n) (X (Suc n))"
    using dependent_nat_choice[of P Q] by blast
  define ch where "ch = fst \<circ> X"
  define \<sigma> where "\<sigma> = (\<lambda>n. lift \<circ> proj z \<circ> snd (X n))"
  have "dp_chain R (DP R) ch \<sigma>"
    unfolding dp_chain_def
  proof
    fix n
    from X[of n] have dp: "ch n \<in> DP R" by (simp add: P_def ch_def)
    from X[of n] obtain g cs bs where cs: "snd (X n) \<cdot> snd (ch n) = Fun (Tup g) cs"
      and bs: "snd (X (Suc n)) \<cdot> fst (ch (Suc n)) = Fun (Tup g) bs"
      and len: "length bs = length cs" and red: "\<forall>i < length cs. (cs ! i, bs ! i) \<in> (rstep dp_ext)\<^sup>*"
      by (auto simp: Q_def ch_def)
    from dp obtain g0 us where t: "snd (ch n) = Fun (Tup g0) (map lift us)"
      by (cases "ch n") (auto elim: DPE)
    from X[of "Suc n"] obtain f1 ls where s: "fst (ch (Suc n)) = Fun (Tup f1) (map lift ls)"
      by (cases "ch (Suc n)") (auto simp: P_def ch_def elim: DPE)
    have "\<sigma> n \<cdot> snd (ch n) = Fun (Tup g) (map (lift \<circ> proj z) cs)"
      using subst_lift_proj[of "snd (X n)" "Tup g0" us cs z] cs t by (auto simp: \<sigma>_def)
    moreover have "\<sigma> (Suc n) \<cdot> fst (ch (Suc n)) = Fun (Tup g) (map (lift \<circ> proj z) bs)"
      using subst_lift_proj[of "snd (X (Suc n))" "Tup f1" ls bs z] bs s by (auto simp: \<sigma>_def)
    moreover have "(Fun (Tup g) (map (lift \<circ> proj z) cs), Fun (Tup g) (map (lift \<circ> proj z) bs))
      \<in> (rstep (lift_trs R))\<^sup>*"
      using len red by (intro rtrancl_rstep_args) (auto intro: rtrancl_rstep_fmap rtrancl_proj)
    ultimately show "ch n \<in> DP R \<and> (\<sigma> n \<cdot> snd (ch n), \<sigma> (Suc n) \<cdot> fst (ch (Suc n)))
      \<in> (rstep (lift_trs R))\<^sup>*" using dp by simp
  qed
  with chain_imp_nonterminating R show False by blast
qed

text \<open>If \<open>R\<close> terminates, so does \<open>R' = R \<union> DP(R)\<close>, by structural induction on terms.\<close>

lemma terminating_dp_ext:
  assumes "is_terminating"
  shows "terminating_trs dp_ext"
proof -
  have "terminating_from (rstep dp_ext) u" for u
  proof (induct u)
    case (Var x)
    show ?case using terminating_from_tsubs[OF assms] by simp
  next
    case (Fun h ts)
    show ?case
    proof (cases h)
      case (Sym f)
      show ?thesis
      proof (rule terminating_from_tsubs[OF assms], intro ballI)
        fix t assume "t \<in> set (tsubs (Fun h ts))"
        then obtain s where "s \<in> set ts" and "t \<in> set (tsubs s)" using Sym by auto
        with Fun show "terminating_from (rstep dp_ext) t"
          by (blast intro: terminating_from_supteq tsubs_supteq)
      qed
    next
      case (Tup f)
      with Fun show ?thesis by (auto intro: terminating_from_Tup_dp_ext[OF assms])
    qed
  qed
  then show ?thesis by (simp add: is_terminating_iff_terminating_from)
qed

end

subsection \<open>Termination by quasi-reduction orderings\<close>

lemma rtrancl_rstep_subset_quasi_rewrite_ordering:
  assumes "quasi_rewrite_ordering q" and "E \<subseteq> q"
  shows "(rstep E)\<^sup>* \<subseteq> q"
proof -
  from assms have refl: "refl q" and trans: "trans q" and rr: "rewrite_relation q"
    unfolding quasi_rewrite_ordering_def quasi_ordering_def by auto
  have rstep: "rstep E \<subseteq> q" using rstep_least[OF assms(2) rr] .
  show ?thesis
  proof (rule subrelI)
    fix a b assume "(a, b) \<in> (rstep E)\<^sup>*"
    then show "(a, b) \<in> q"
    proof (induct rule: rtrancl_induct)
      case base
      then show ?case using refl by (simp add: refl_on_def)
    next
      case (step b c)
      then show ?case using rstep trans by (meson subsetD transD)
    qed
  qed
qed

lemma no_infinite_descent:
  assumes "well_founded r" and "\<And>i. (f i, f (Suc i)) \<in> r"
  shows False
  using assms unfolding well_founded_iff_wf wf_iff_no_infinite_down_chain by auto

context TRS
begin

text \<open>If \<open>R\<close> terminates, then \<open>\<succeq> = \<rightarrow>\<^sup>*\<^sub>R\<^sub>'\<close> is a quasi-reduction ordering with \<open>l \<succeq> r\<close> for all
  rules and \<open>s \<succeq> t\<close>, \<open>s \<succ> t\<close> for all dependency pairs (proof of Theorem 5.4.10).\<close>

lemma quasi_reduction_ordering_dp_ext:
  assumes R: "is_terminating"
  shows "quasi_reduction_ordering ((rstep dp_ext)\<^sup>*)" and "lift_trs R \<subseteq> (rstep dp_ext)\<^sup>*"
    and "DP R \<subseteq> (rstep dp_ext)\<^sup>*" and "DP R \<subseteq> stable_strict ((rstep dp_ext)\<^sup>*)"
proof -
  let ?q = "(rstep dp_ext)\<^sup>*"
  have wf: "wf (((rstep dp_ext)\<^sup>+)\<inverse>)"
    using terminating_dp_ext[OF R]
    by (simp add: is_terminating_iff_wf trancl_converse[symmetric] wf_trancl)
  have "strict_part ?q \<subseteq> (rstep dp_ext)\<^sup>+"
    by (auto simp: strict_part_def rtrancl_eq_or_trancl)
  then have "well_founded (strict_part ?q)"
    using wf unfolding well_founded_iff_wf by (meson converse_mono wf_subset)
  then show "quasi_reduction_ordering ?q"
    unfolding quasi_reduction_ordering_def quasi_rewrite_ordering_def quasi_ordering_def
    by (simp add: refl_rtrancl trans_rtrancl rewrite_relation_rtrancl rewrite_relation_rstep
        well_founded_stable_strict)
  show "lift_trs R \<subseteq> ?q" and "DP R \<subseteq> ?q" using subset_rstep[of dp_ext] by auto
  show "DP R \<subseteq> stable_strict ?q"
  proof
    fix p assume p: "p \<in> DP R"
    obtain s t where [simp]: "p = (s, t)" by (cases p)
    show "p \<in> stable_strict ?q"
      unfolding \<open>p = (s, t)\<close>
    proof (rule stable_strictI)
      fix \<sigma> :: "('f dpsym, 'v) subst"
      have step: "(\<sigma> \<cdot> s, \<sigma> \<cdot> t) \<in> rstep dp_ext"
        using p by (intro rstepI[where p = "[]" and l = s and r = t]) auto
      moreover have "(\<sigma> \<cdot> t, \<sigma> \<cdot> s) \<notin> ?q"
      proof
        assume "(\<sigma> \<cdot> t, \<sigma> \<cdot> s) \<in> ?q"
        with step have "(\<sigma> \<cdot> s, \<sigma> \<cdot> s) \<in> (rstep dp_ext)\<^sup>+" by auto
        then have "(\<sigma> \<cdot> s, \<sigma> \<cdot> s) \<in> ((rstep dp_ext)\<^sup>+)\<inverse>" by simp
        with wf_not_refl[OF wf] show False by blast
      qed
      ultimately show "(\<sigma> \<cdot> s, \<sigma> \<cdot> t) \<in> ?q \<and> (\<sigma> \<cdot> t, \<sigma> \<cdot> s) \<notin> ?q" by auto
    qed
  qed
qed

text \<open>Theorem 5.4.10.\<close>

theorem terminating_iff_quasi_reduction_ordering:
  "is_terminating \<longleftrightarrow>
    (\<exists>q. quasi_reduction_ordering q \<and> lift_trs R \<subseteq> q \<and> DP R \<subseteq> stable_strict q)"
proof
  assume "is_terminating"
  from quasi_reduction_ordering_dp_ext[OF this]
  show "\<exists>q. quasi_reduction_ordering q \<and> lift_trs R \<subseteq> q \<and> DP R \<subseteq> stable_strict q"
    by blast
next
  assume "\<exists>q. quasi_reduction_ordering q \<and> lift_trs R \<subseteq> q \<and> DP R \<subseteq> stable_strict q"
  then obtain q where q: "quasi_reduction_ordering q" and rules: "lift_trs R \<subseteq> q"
    and dps: "DP R \<subseteq> stable_strict q" by blast
  note qD = quasi_reduction_orderingD[OF q]
  show "is_terminating"
  proof (rule ccontr)
    assume "\<not> is_terminating"
    then obtain ch \<sigma> where chain: "dp_chain R (DP R) ch \<sigma>"
      by (rule nonterminating_minimal_chain)
    have red: "(rstep (lift_trs R))\<^sup>* \<subseteq> q"
      using q rules unfolding quasi_reduction_ordering_def
      by (intro rtrancl_rstep_subset_quasi_rewrite_ordering) auto
    have "(\<sigma> i \<cdot> fst (ch i), \<sigma> (Suc i) \<cdot> fst (ch (Suc i))) \<in> stable_strict q" for i
    proof -
      have "ch i \<in> stable_strict q" using dp_chainD(1)[OF chain] dps by blast
      then have "(\<sigma> i \<cdot> fst (ch i), \<sigma> i \<cdot> snd (ch i)) \<in> stable_strict q"
        using stable_strict_closed_subst[unfolded closed_subst_def] by (cases "ch i") auto
      moreover have "(\<sigma> i \<cdot> snd (ch i), \<sigma> (Suc i) \<cdot> fst (ch (Suc i))) \<in> q"
        using dp_chainD(2)[OF chain] red by blast
      ultimately show ?thesis by (rule stable_strict_quasi_trans[OF qD(2,3)])
    qed
    with qD(5) show False by (rule no_infinite_descent)
  qed
qed

end

subsection \<open>Dependency graphs and cycles\<close>

text \<open>Definition 5.4.11. There is an arc from \<open>(s, t)\<close> to \<open>(u, v)\<close> if \<open>(s, t)(u, v)\<close> is a chain,
  i.e.\ \<open>\<sigma>(t) \<rightarrow>\<^sup>*\<^sub>R \<tau>(u)\<close> for some \<open>\<sigma>\<close> and \<open>\<tau>\<close>.\<close>

definition DG :: "('f, 'v) term rel \<Rightarrow> ('f, 'v) dp rel" where
  "DG R = {(st, uv). st \<in> DP R \<and> uv \<in> DP R \<and>
     (\<exists>\<sigma> \<tau>. (\<sigma> \<cdot> snd st, \<tau> \<cdot> fst uv) \<in> (rstep (lift_trs R))\<^sup>*)}"

text \<open>Definition 5.4.12, for an arbitrary graph \<open>G\<close> on dependency pairs: a nonempty set \<open>P\<close>
  is a cycle if any two elements of \<open>P\<close> are connected by a nonempty path through \<open>P\<close>.\<close>

definition cycle :: "('f, 'v) dp rel \<Rightarrow> ('f, 'v) dp set \<Rightarrow> bool" where
  "cycle G P \<longleftrightarrow> P \<noteq> {} \<and> (\<forall>a \<in> P. \<forall>b \<in> P. (a, b) \<in> (G \<inter> P \<times> P)\<^sup>+)"

lemma cycle_mono: "G \<subseteq> G' \<Longrightarrow> cycle G P \<Longrightarrow> cycle G' P"
  unfolding cycle_def by (meson Int_mono order_refl trancl_mono)

lemma cycle_DG_subset: "cycle (DG R) P \<Longrightarrow> P \<subseteq> DP R"
  unfolding cycle_def DG_def by (blast dest: tranclD)

lemma dp_chain_mono: "P \<subseteq> P' \<Longrightarrow> dp_chain R P ch \<sigma> \<Longrightarrow> dp_chain R P' ch \<sigma>"
  unfolding dp_chain_def by blast

text \<open>A finite TRS has finitely many dependency pairs.\<close>

lemma finite_supteq: "finite {u. t \<unrhd> u}"
proof -
  have "{u. t \<unrhd> u} = (\<lambda>p. t |_ p) ` poss t" by (auto simp: supteq_def)
  then show ?thesis by simp
qed

fun mark :: "('f, 'v) term \<Rightarrow> ('f dpsym, 'v) term" where
  "mark (Var x) = Var x"
| "mark (Fun f ts) = Fun (Tup f) (map lift ts)"

lemma finite_DP:
  assumes "finite R"
  shows "finite (DP R)"
proof -
  have "DP R \<subseteq> (\<lambda>(l, u). (mark l, mark u)) ` (\<Union>(l, r) \<in> R. {l} \<times> {u. r \<unrhd> u})"
    by (force simp: DP_def)
  moreover have "finite (\<Union>(l, r) \<in> R. {l} \<times> {u. r \<unrhd> u})"
    using assms finite_supteq by auto
  ultimately show ?thesis by (meson finite_imageI finite_subset)
qed

text \<open>If there are only finitely many dependency pairs, every infinite chain has a tail
  consisting of pairs from a single cycle of the dependency graph, each of which occurs
  infinitely often: take for \<open>P\<close> the set of pairs occurring infinitely often.\<close>

lemma dp_chain_cycle:
  assumes fin: "finite (DP R)" and chain: "dp_chain R (DP R) ch \<sigma>"
  obtains P k where "cycle (DG R) P" and "dp_chain R P (\<lambda>i. ch (i + k)) (\<lambda>i. \<sigma> (i + k))"
    and "\<And>p. p \<in> P \<Longrightarrow> \<exists>\<^sub>\<infinity>i. ch (i + k) = p"
proof -
  define P where "P = {p. \<exists>\<^sub>\<infinity>i. ch i = p}"
  have "\<forall>\<^sub>\<infinity>i. \<forall>q \<in> DP R - P. ch i \<noteq> q"
    using fin by (intro eventually_ball_finite) (auto simp: P_def not_frequently)
  then have "\<forall>\<^sub>\<infinity>i. ch i \<in> P"
    by (rule MOST_mono) (use dp_chainD(1)[OF chain] in blast)
  then obtain k where k: "\<And>i. k \<le> i \<Longrightarrow> ch i \<in> P" by (auto simp: MOST_nat_le)
  have edge: "(ch i, ch (Suc i)) \<in> DG R" for i
    using dp_chainD[OF chain, of i] dp_chainD(1)[OF chain, of "Suc i"] by (auto simp: DG_def)
  have path: "(ch i, ch (i + Suc n)) \<in> (DG R \<inter> P \<times> P)\<^sup>+" if "k \<le> i" for i n
  proof (induct n)
    case 0
    show ?case using edge k that by auto
  next
    case (Suc n)
    have "(ch (i + Suc n), ch (i + Suc (Suc n))) \<in> DG R \<inter> P \<times> P"
      using edge[of "i + Suc n"] k that by auto
    with Suc show ?case by (rule trancl_into_trancl)
  qed
  have "cycle (DG R) P"
    unfolding cycle_def
  proof (intro conjI ballI)
    show "P \<noteq> {}" using k by blast
  next
    fix a b assume "a \<in> P" "b \<in> P"
    then have a: "\<exists>\<^sub>\<infinity>i. ch i = a" and b: "\<exists>\<^sub>\<infinity>i. ch i = b" by (auto simp: P_def)
    from a obtain i where i: "k \<le> i" "ch i = a" by (auto simp: INFM_nat_le)
    from b obtain j where j: "i < j" "ch j = b" by (auto simp: INFM_nat)
    with i path[of i "j - Suc i"] show "(a, b) \<in> (DG R \<inter> P \<times> P)\<^sup>+" by simp
  qed
  moreover have "dp_chain R P (\<lambda>i. ch (i + k)) (\<lambda>i. \<sigma> (i + k))"
    using dp_chainD(2)[OF chain] k unfolding dp_chain_def by simp
  moreover have "\<exists>\<^sub>\<infinity>i. ch (i + k) = p" if "p \<in> P" for p
    unfolding INFM_nat
  proof
    fix m
    from that obtain n where "m + k < n" "ch n = p" by (auto simp: P_def INFM_nat)
    then show "\<exists>n>m. ch (n + k) = p" by (intro exI[of _ "n - k"]) auto
  qed
  ultimately show ?thesis using that by blast
qed

text \<open>Along a chain of pairs \<open>(s\<^sub>i, t\<^sub>i)\<close> with \<open>s\<^sub>i \<succeq> t\<^sub>i\<close>, the instances \<open>\<sigma>\<^sub>i(s\<^sub>i)\<close> decrease
  w.r.t.\ \<open>\<succeq>\<close>, and strictly at every pair with \<open>s\<^sub>i \<succ> t\<^sub>i\<close>.\<close>

lemma dp_chain_quasi_descent:
  assumes q: "quasi_reduction_ordering q" and rules: "lift_trs R \<subseteq> q" and P: "P \<subseteq> q"
    and chain: "dp_chain R P ch \<sigma>"
  shows "i \<le> j \<Longrightarrow> (\<sigma> i \<cdot> fst (ch i), \<sigma> j \<cdot> fst (ch j)) \<in> q"
    and "ch i \<in> stable_strict q \<Longrightarrow>
      (\<sigma> i \<cdot> fst (ch i), \<sigma> (Suc i) \<cdot> fst (ch (Suc i))) \<in> stable_strict q"
proof -
  note qD = quasi_reduction_orderingD[OF q]
  have red: "(\<sigma> i \<cdot> snd (ch i), \<sigma> (Suc i) \<cdot> fst (ch (Suc i))) \<in> q" for i
    using dp_chainD(2)[OF chain] q rules
      rtrancl_rstep_subset_quasi_rewrite_ordering[of q "lift_trs R"]
    unfolding quasi_reduction_ordering_def by blast
  have st: "(\<sigma> i \<cdot> fst (ch i), \<sigma> i \<cdot> snd (ch i)) \<in> q" for i
    using dp_chainD(1)[OF chain, of i] P closed_substD[OF qD(3)] by (cases "ch i") auto
  have step: "(\<sigma> i \<cdot> fst (ch i), \<sigma> (Suc i) \<cdot> fst (ch (Suc i))) \<in> q" for i
    using st red qD(2) by (meson transD)
  show "(\<sigma> i \<cdot> fst (ch i), \<sigma> j \<cdot> fst (ch j)) \<in> q" if "i \<le> j"
    using that
  proof (induct j)
    case 0
    then show ?case using qD(1) by (simp add: refl_on_def)
  next
    case (Suc j)
    show ?case
    proof (cases "i = Suc j")
      case True
      then show ?thesis using qD(1) by (simp add: refl_on_def)
    next
      case False
      with Suc have "(\<sigma> i \<cdot> fst (ch i), \<sigma> j \<cdot> fst (ch j)) \<in> q" by simp
      with step[of j] qD(2) show ?thesis by (meson transD)
    qed
  qed
  assume "ch i \<in> stable_strict q"
  then have "(\<sigma> i \<cdot> fst (ch i), \<sigma> i \<cdot> snd (ch i)) \<in> stable_strict q"
    using stable_strict_closed_subst[unfolded closed_subst_def] by (cases "ch i") auto
  with red show "(\<sigma> i \<cdot> fst (ch i), \<sigma> (Suc i) \<cdot> fst (ch (Suc i))) \<in> stable_strict q"
    using stable_strict_quasi_trans[OF qD(2,3)] by blast
qed

context TRS
begin

text \<open>Theorem 5.4.13.\<close>

theorem terminating_iff_no_cycle_chain:
  assumes "finite R"
  shows "is_terminating \<longleftrightarrow> (\<forall>P. cycle (DG R) P \<longrightarrow> (\<nexists>ch \<sigma>. dp_chain R P ch \<sigma>))"
proof
  assume "is_terminating"
  then show "\<forall>P. cycle (DG R) P \<longrightarrow> (\<nexists>ch \<sigma>. dp_chain R P ch \<sigma>)"
    using chain_imp_nonterminating dp_chain_mono cycle_DG_subset by blast
next
  assume no_chain: "\<forall>P. cycle (DG R) P \<longrightarrow> (\<nexists>ch \<sigma>. dp_chain R P ch \<sigma>)"
  show "is_terminating"
  proof (rule ccontr)
    assume "\<not> is_terminating"
    then obtain ch \<sigma> where chain: "dp_chain R (DP R) ch \<sigma>" by (rule nonterminating_minimal_chain)
    obtain P k where "cycle (DG R) P" and "dp_chain R P (\<lambda>i. ch (i + k)) (\<lambda>i. \<sigma> (i + k))"
      and "\<And>p. p \<in> P \<Longrightarrow> \<exists>\<^sub>\<infinity>i. ch (i + k) = p"
      by (rule dp_chain_cycle[OF finite_DP[OF assms] chain]) blast
    with no_chain show False by blast
  qed
qed

text \<open>Theorem 5.4.14: different cycles may be handled by different quasi-orderings. By the
  proof of Theorem 5.4.13, a non-terminating \<open>R\<close> has an infinite chain from a cycle \<open>P\<close> in
  which every pair of \<open>P\<close> occurs infinitely often; in particular the strictly decreasing pair
  does, which yields an infinite descending sequence for \<open>\<succ>\<close>.\<close>

theorem terminating_iff_cycle_quasi_reduction_orderings:
  assumes "finite R"
  shows "is_terminating \<longleftrightarrow> (\<forall>P. cycle (DG R) P \<longrightarrow> (\<exists>q. quasi_reduction_ordering q \<and>
    lift_trs R \<subseteq> q \<and> P \<subseteq> q \<and> (\<exists>p \<in> P. p \<in> stable_strict q)))"
proof
  assume "is_terminating"
  note dp = quasi_reduction_ordering_dp_ext[OF this]
  show "\<forall>P. cycle (DG R) P \<longrightarrow> (\<exists>q. quasi_reduction_ordering q \<and>
    lift_trs R \<subseteq> q \<and> P \<subseteq> q \<and> (\<exists>p \<in> P. p \<in> stable_strict q))"
  proof (intro allI impI)
    fix P assume P: "cycle (DG R) P"
    then have "P \<subseteq> DP R" and "P \<noteq> {}" by (auto simp: cycle_DG_subset cycle_def)
    with dp show "\<exists>q. quasi_reduction_ordering q \<and> lift_trs R \<subseteq> q \<and> P \<subseteq> q \<and>
      (\<exists>p \<in> P. p \<in> stable_strict q)" by blast
  qed
next
  assume orders: "\<forall>P. cycle (DG R) P \<longrightarrow> (\<exists>q. quasi_reduction_ordering q \<and>
    lift_trs R \<subseteq> q \<and> P \<subseteq> q \<and> (\<exists>p \<in> P. p \<in> stable_strict q))"
  show "is_terminating"
  proof (rule ccontr)
    assume "\<not> is_terminating"
    then obtain ch \<sigma> where chain: "dp_chain R (DP R) ch \<sigma>" by (rule nonterminating_minimal_chain)
    obtain P k where cyc: "cycle (DG R) P" and chain': "dp_chain R P (\<lambda>i. ch (i + k)) (\<lambda>i. \<sigma> (i + k))"
      and inf: "\<And>p. p \<in> P \<Longrightarrow> \<exists>\<^sub>\<infinity>i. ch (i + k) = p"
      by (rule dp_chain_cycle[OF finite_DP[OF assms] chain]) blast
    from orders cyc obtain q p where q: "quasi_reduction_ordering q" and rules: "lift_trs R \<subseteq> q"
      and Pq: "P \<subseteq> q" and p: "p \<in> P" and strict: "p \<in> stable_strict q" by blast
    note desc = dp_chain_quasi_descent[OF q rules Pq chain']
    define S where "S = {i. ch (i + k) = p}"
    have S: "infinite S" using inf[OF p] by (simp add: S_def INFM_iff_infinite)
    define e where "e = enumerate S"
    let ?a = "\<lambda>i. \<sigma> (i + k) \<cdot> fst (ch (i + k))"
    have "(?a (e n), ?a (e (Suc n))) \<in> stable_strict q" for n
    proof -
      have "ch (e n + k) = p" using enumerate_in_set[OF S] by (simp add: e_def S_def)
      then have "(?a (e n), ?a (Suc (e n))) \<in> stable_strict q"
        using desc(2)[of "e n"] strict by simp
      moreover have "Suc (e n) \<le> e (Suc n)"
        using enumerate_mono[of n "Suc n" S] S by (simp add: e_def Suc_leI)
      then have "(?a (Suc (e n)), ?a (e (Suc n))) \<in> q" by (rule desc(1))
      ultimately show ?thesis
        using stable_strict_quasi_trans[OF quasi_reduction_orderingD(2,3)[OF q]] by blast
    qed
    with quasi_reduction_orderingD(5)[OF q] show False by (rule no_infinite_descent)
  qed
qed

end

subsection \<open>Argument filterings\<close>

text \<open>Definition 5.4.15. An argument filtering system (AFS) has at most one rule
  \<open>f(x\<^sub>1, \<dots>, x\<^sub>n) \<rightarrow> r\<close> per symbol \<open>f\<close> of arity \<open>n\<close>, where \<open>r\<close> is either some \<open>x\<^sub>i\<close> or
  \<open>f'(x\<^sub>i\<^sub>1, \<dots>, x\<^sub>i\<^sub>m)\<close> for a fresh symbol \<open>f'\<close> and distinct \<open>i\<^sub>1, \<dots>, i\<^sub>m\<close>. We represent an AFS by
  a map \<open>\<pi>\<close> from symbols with arities to \<open>None\<close> (no rule), \<open>Some (Proj i)\<close> (the rule
  \<open>f(x\<^sub>1, \<dots>, x\<^sub>n) \<rightarrow> x\<^sub>i\<^sub>+\<^sub>1\<close>) or \<open>Some (Keep [i\<^sub>1, \<dots>, i\<^sub>m])\<close> (the rule
  \<open>f(x\<^sub>1, \<dots>, x\<^sub>n) \<rightarrow> f'(x\<^sub>i\<^sub>1\<^sub>+\<^sub>1, \<dots>, x\<^sub>i\<^sub>m\<^sub>+\<^sub>1)\<close>; positions are counted from 0). Since terms are not
  restricted to a signature, we write the fresh symbol \<open>f'\<close> as \<open>f\<close> applied to fewer arguments.
  Every AFS is convergent, and the normal form \<open>t\<down>\<^sub>A\<close> of \<open>t\<close> is computed by \<open>afs \<pi> t\<close>. The
  well-formedness conditions of the book are collected in \<open>afs_wf\<close>; Lemma 5.4.16 below holds
  without them.\<close>

datatype afs_entry = Proj nat | Keep "nat list"

type_synonym 'f afs = "'f \<times> nat \<Rightarrow> afs_entry option"

definition afs_wf :: "'f afs \<Rightarrow> bool" where
  "afs_wf \<pi> \<longleftrightarrow> (\<forall>f n i. \<pi> (f, n) = Some (Proj i) \<longrightarrow> i < n) \<and>
    (\<forall>f n ks. \<pi> (f, n) = Some (Keep ks) \<longrightarrow> distinct ks \<and> (\<forall>i \<in> set ks. i < n))"

lemma size_nth_less: "i < length ts \<Longrightarrow> size (ts ! i) < Suc (size_list size ts)"
  using size_list_estimation'[OF nth_mem, of i ts "size (ts ! i)" size] by simp

lemma size_mem_less: "t \<in> set ts \<Longrightarrow> size t < Suc (size_list size ts)"
  using size_list_estimation'[of t ts "size t" size] by simp

function afs :: "'f afs \<Rightarrow> ('f, 'v) term \<Rightarrow> ('f, 'v) term" where
  "afs \<pi> (Var x) = Var x"
| "afs \<pi> (Fun f ts) = (case \<pi> (f, length ts) of
     None \<Rightarrow> Fun f (map (afs \<pi>) ts)
   | Some (Proj i) \<Rightarrow> if i < length ts then afs \<pi> (ts ! i) else Fun f []
   | Some (Keep ks) \<Rightarrow> Fun f (map (\<lambda>i. afs \<pi> (ts ! i)) (filter (\<lambda>i. i < length ts) ks)))"
  by pat_completeness auto
termination
  by (relation "measure (\<lambda>(\<pi>, t). size t)") (auto simp: size_nth_less size_mem_less)

lemma afs_empty [simp]: "afs (\<lambda>_. None) t = t"
  by (induct t) (auto simp: map_idI)

lemma vars_afs: "vars (afs \<pi> t) \<subseteq> vars t"
proof (induct \<pi> t rule: afs.induct)
  case (2 \<pi> f ts)
  then show ?case
    by (auto split: option.splits afs_entry.splits) (fastforce dest: nth_mem)+
qed simp

lemma ground_afs: "ground t \<Longrightarrow> ground (afs \<pi> t)"
  using vars_afs[of \<pi> t] unfolding ground_def by auto

lemma afs_subst: "afs \<pi> (\<sigma> \<cdot> t) = (afs \<pi> \<circ> \<sigma>) \<cdot> afs \<pi> t"
proof (induct t)
  case (Fun f ts)
  then show ?case
    by (auto split: option.splits afs_entry.splits intro: nth_mem)
qed simp

text \<open>Filtering commutes with contexts in the sense that a step \<open>u \<succeq> v\<close> in one argument
  becomes a step (or an equality) in the filtered terms.\<close>

lemma afs_compatible_ops:
  assumes "refl q" and "trans q" and "compatible_ops q" and "(afs \<pi> u, afs \<pi> v) \<in> q"
  shows "(afs \<pi> (Fun f (us @ u # vs)), afs \<pi> (Fun f (us @ v # vs))) \<in> q"
proof -
  let ?us = "us @ u # vs" and ?vs = "us @ v # vs"
  have refl: "(x, x) \<in> q" for x using assms(1) by (simp add: refl_on_def)
  have nth: "(afs \<pi> (?us ! i), afs \<pi> (?vs ! i)) \<in> q" for i
    using assms(4) refl by (cases "i = length us") (auto simp: nth_append)
  have len: "length ?vs = length ?us" by simp
  show ?thesis
  proof (cases "\<pi> (f, length ?us)")
    case None
    then show ?thesis using len compatible_opsD[OF assms(3,4), of f "map (afs \<pi>) us" "map (afs \<pi>) vs"]
      by (simp del: length_append)
  next
    case (Some e)
    then show ?thesis
    proof (cases e)
      case (Proj i)
      then show ?thesis using Some len nth refl by (simp del: length_append)
    next
      case (Keep ks)
      let ?ks = "filter (\<lambda>i. i < length ?us) ks"
      have "(Fun f (map (\<lambda>i. afs \<pi> (?us ! i)) ?ks), Fun f (map (\<lambda>i. afs \<pi> (?vs ! i)) ?ks)) \<in> q"
        using nth by (intro closed_ops_args[OF assms(1-3)]) auto
      then show ?thesis using Keep Some len by (simp del: length_append)
    qed
  qed
qed

text \<open>Lemma 5.4.16. If the filtered constraints are satisfied by a quasi-reduction ordering
  \<open>\<succeq>\<close>, then the original constraints are satisfied by \<open>u \<succeq>' v \<Longleftrightarrow> u\<down>\<^sub>A \<succeq> v\<down>\<^sub>A\<close>.\<close>

definition afs_ord :: "'f afs \<Rightarrow> ('f, 'v) term rel \<Rightarrow> ('f, 'v) term rel" where
  "afs_ord \<pi> q = {(u, v). (afs \<pi> u, afs \<pi> v) \<in> q}"

lemma afs_ord_quasi_reduction_ordering:
  assumes q: "quasi_reduction_ordering q"
  shows "quasi_reduction_ordering (afs_ord \<pi> q)"
proof -
  note qD = quasi_reduction_orderingD[OF q]
  have "refl (afs_ord \<pi> q)" using qD(1) by (simp add: afs_ord_def refl_on_def)
  moreover have "trans (afs_ord \<pi> q)" using qD(2) by (auto simp: afs_ord_def trans_def)
  moreover have "compatible_ops (afs_ord \<pi> q)"
    unfolding compatible_ops_def afs_ord_def using afs_compatible_ops[OF qD(1,2,4)] by blast
  moreover have "closed_subst (afs_ord \<pi> q)"
    unfolding closed_subst_def afs_ord_def by (simp add: afs_subst closed_substD[OF qD(3)])
  moreover have "well_founded (stable_strict (afs_ord \<pi> q))"
  proof -
    let ?\<sigma> = "\<lambda>x. Fun undefined [] :: ('a, 'b) term"
    have "(stable_strict (afs_ord \<pi> q))\<inverse> \<subseteq> inv_image ((stable_strict q)\<inverse>) (\<lambda>t. afs \<pi> (?\<sigma> \<cdot> t))"
    proof
      fix p assume "p \<in> (stable_strict (afs_ord \<pi> q))\<inverse>"
      then obtain s t where p: "p = (t, s)" and st: "(s, t) \<in> stable_strict (afs_ord \<pi> q)" by auto
      have g: "ground (afs \<pi> (?\<sigma> \<cdot> u))" for u
        by (intro ground_afs ground_subst_apply ground_subst_const)
      from stable_strictD[OF st ground_subst_const]
      have "(afs \<pi> (?\<sigma> \<cdot> s), afs \<pi> (?\<sigma> \<cdot> t)) \<in> q" and "(afs \<pi> (?\<sigma> \<cdot> t), afs \<pi> (?\<sigma> \<cdot> s)) \<notin> q"
        by (auto simp: afs_ord_def)
      then have "(afs \<pi> (?\<sigma> \<cdot> s), afs \<pi> (?\<sigma> \<cdot> t)) \<in> stable_strict q"
        by (intro stable_strictI) (simp add: g)
      then show "p \<in> inv_image ((stable_strict q)\<inverse>) (\<lambda>t. afs \<pi> (?\<sigma> \<cdot> t))" by (simp add: p)
    qed
    with qD(5) show ?thesis unfolding well_founded_iff_wf by (blast intro: wf_subset)
  qed
  ultimately show ?thesis
    unfolding quasi_reduction_ordering_def quasi_rewrite_ordering_def quasi_ordering_def
      rewrite_relation_def by blast
qed

lemma afs_ord_stable_strict:
  assumes "(afs \<pi> s, afs \<pi> t) \<in> stable_strict q"
  shows "(s, t) \<in> stable_strict (afs_ord \<pi> q)"
proof (rule stable_strictI)
  fix \<sigma> :: "('a, 'b) subst" assume "ground_subst \<sigma>"
  then have "ground_subst (afs \<pi> \<circ> \<sigma>)"
    unfolding ground_subst_def by (simp add: ground_afs)
  from stable_strictD[OF assms this] show "(\<sigma> \<cdot> s, \<sigma> \<cdot> t) \<in> afs_ord \<pi> q \<and> (\<sigma> \<cdot> t, \<sigma> \<cdot> s) \<notin> afs_ord \<pi> q"
    by (simp add: afs_ord_def afs_subst)
qed

lemma afs_constraints:
  assumes "quasi_reduction_ordering q"
    and "\<And>s t. (s, t) \<in> Geq \<Longrightarrow> (afs \<pi> s, afs \<pi> t) \<in> q"
    and "\<And>s t. (s, t) \<in> Gt \<Longrightarrow> (afs \<pi> s, afs \<pi> t) \<in> stable_strict q"
  shows "\<exists>q'. quasi_reduction_ordering q' \<and> Geq \<subseteq> q' \<and> Gt \<subseteq> stable_strict q'"
proof (intro exI[of _ "afs_ord \<pi> q"] conjI)
  show "quasi_reduction_ordering (afs_ord \<pi> q)" by (rule afs_ord_quasi_reduction_ordering[OF assms(1)])
  show "Geq \<subseteq> afs_ord \<pi> q" using assms(2) by (auto simp: afs_ord_def)
  show "Gt \<subseteq> stable_strict (afs_ord \<pi> q)" using assms(3) afs_ord_stable_strict[of \<pi> _ _ q] by auto
qed

text \<open>The conditions of Corollary 5.4.17 on a set \<open>P\<close> of dependency pairs: there are an AFS
  \<open>A\<close> and a quasi-reduction ordering \<open>\<succeq>\<close> with \<open>l\<down>\<^sub>A \<succeq> r\<down>\<^sub>A\<close> for all rules \<open>l \<rightarrow> r\<close> of \<open>R\<close>,
  \<open>s\<down>\<^sub>A \<succeq> t\<down>\<^sub>A\<close> for all \<open>(s, t) \<in> P\<close>, and \<open>s\<down>\<^sub>A \<succ> t\<down>\<^sub>A\<close> for at least one \<open>(s, t) \<in> P\<close>.\<close>

definition afs_solvable :: "('f, 'v) term rel \<Rightarrow> ('f, 'v) dp set \<Rightarrow> bool" where
  "afs_solvable R P \<longleftrightarrow> (\<exists>(\<pi> :: 'f dpsym afs) (q :: ('f dpsym, 'v) term rel).
     quasi_reduction_ordering q \<and>
     (\<forall>(l, r) \<in> lift_trs R. (afs \<pi> l, afs \<pi> r) \<in> q) \<and>
     (\<forall>(s, t) \<in> P. (afs \<pi> s, afs \<pi> t) \<in> q) \<and>
     (\<exists>(s, t) \<in> P. (afs \<pi> s, afs \<pi> t) \<in> stable_strict q))"

lemma afs_solvable_imp:
  assumes "afs_solvable R P"
  shows "\<exists>q. quasi_reduction_ordering q \<and> lift_trs R \<subseteq> q \<and> P \<subseteq> q \<and> (\<exists>p \<in> P. p \<in> stable_strict q)"
proof -
  from assms obtain \<pi> q s t where q: "quasi_reduction_ordering q"
    and rules: "\<forall>(l, r) \<in> lift_trs R. (afs \<pi> l, afs \<pi> r) \<in> q"
    and P: "\<forall>(s, t) \<in> P. (afs \<pi> s, afs \<pi> t) \<in> q"
    and st: "(s, t) \<in> P" "(afs \<pi> s, afs \<pi> t) \<in> stable_strict q"
    unfolding afs_solvable_def by blast
  have "\<exists>q'. quasi_reduction_ordering q' \<and> lift_trs R \<union> P \<subseteq> q' \<and> {(s, t)} \<subseteq> stable_strict q'"
    by (rule afs_constraints[OF q]) (use rules P st in auto)
  with st(1) show ?thesis by blast
qed

context TRS
begin

lemma terminating_afs_solvable:
  assumes "is_terminating" and "P \<subseteq> DP R" and "P \<noteq> {}"
  shows "afs_solvable R P"
proof -
  note dp = quasi_reduction_ordering_dp_ext[OF assms(1)]
  from assms(3) obtain s t where st: "(s, t) \<in> P" by auto
  let ?q = "(rstep dp_ext)\<^sup>*"
  have "\<forall>(l, r) \<in> lift_trs R. (afs (\<lambda>_. None) l, afs (\<lambda>_. None) r) \<in> ?q" using dp(2) by auto
  moreover have "\<forall>(s, t) \<in> P. (afs (\<lambda>_. None) s, afs (\<lambda>_. None) t) \<in> ?q"
    using dp(3) assms(2) by auto
  moreover have "(afs (\<lambda>_. None) s, afs (\<lambda>_. None) t) \<in> stable_strict ?q"
    using dp(4) assms(2) st by auto
  ultimately show ?thesis
    unfolding afs_solvable_def using dp(1) st by blast
qed

text \<open>Corollary 5.4.17, generalized to any graph \<open>G\<close> on the dependency pairs that contains
  the dependency graph; Corollary 5.4.19 below is the instance \<open>G = EDG(R)\<close>.\<close>

lemma terminating_iff_afs_solvable_graph:
  assumes "finite R" and "DG R \<subseteq> G" and "G \<subseteq> DP R \<times> DP R"
  shows "is_terminating \<longleftrightarrow> (\<forall>P. cycle G P \<longrightarrow> afs_solvable R P)"
proof
  assume R: "is_terminating"
  show "\<forall>P. cycle G P \<longrightarrow> afs_solvable R P"
  proof (intro allI impI)
    fix P assume P: "cycle G P"
    then have "P \<subseteq> DP R"
      using assms(3) unfolding cycle_def by (blast dest: tranclD)
    moreover have "P \<noteq> {}" using P by (simp add: cycle_def)
    ultimately show "afs_solvable R P" by (rule terminating_afs_solvable[OF R])
  qed
next
  assume sol: "\<forall>P. cycle G P \<longrightarrow> afs_solvable R P"
  have "\<forall>P. cycle (DG R) P \<longrightarrow> (\<exists>q. quasi_reduction_ordering q \<and>
    lift_trs R \<subseteq> q \<and> P \<subseteq> q \<and> (\<exists>p \<in> P. p \<in> stable_strict q))"
  proof (intro allI impI)
    fix P assume "cycle (DG R) P"
    then have "cycle G P" by (rule cycle_mono[OF assms(2)])
    with sol have "afs_solvable R P" by blast
    then show "\<exists>q. quasi_reduction_ordering q \<and> lift_trs R \<subseteq> q \<and> P \<subseteq> q \<and>
      (\<exists>p \<in> P. p \<in> stable_strict q)" by (rule afs_solvable_imp)
  qed
  then show "is_terminating"
    using terminating_iff_cycle_quasi_reduction_orderings[OF assms(1)] by simp
qed

text \<open>Corollary 5.4.17.\<close>

corollary terminating_iff_afs_solvable:
  assumes "finite R"
  shows "is_terminating \<longleftrightarrow> (\<forall>P. cycle (DG R) P \<longrightarrow> afs_solvable R P)"
  by (rule terminating_iff_afs_solvable_graph[OF assms order_refl]) (auto simp: DG_def)

end

subsection \<open>The estimated dependency graph\<close>

text \<open>\<open>CAP(t)\<close> replaces every subterm of \<open>t\<close> with a defined root symbol by a fresh variable,
  and \<open>REN(t)\<close> replaces every variable by a fresh one. We compute \<open>REN(CAP(t))\<close> in one pass,
  naming the fresh variable introduced at position \<open>p\<close> by \<open>Inr p\<close>; the variables of the
  other term are embedded by \<open>Inl\<close>, so the two are kept apart.\<close>

fun vmap :: "('v \<Rightarrow> 'w) \<Rightarrow> ('f, 'v) term \<Rightarrow> ('f, 'w) term" where
  "vmap h (Var x) = Var (h x)"
| "vmap h (Fun f ts) = Fun f (map (vmap h) ts)"

lemma subst_apply_vmap:
  assumes "\<And>x. \<sigma> (h x) = vmap h (\<tau> x)"
  shows "\<sigma> \<cdot> vmap h t = vmap h (\<tau> \<cdot> t)"
  by (induct t) (auto simp: assms)

function rencap :: "('f \<times> nat \<Rightarrow> bool) \<Rightarrow> pos \<Rightarrow> ('f, 'v) term \<Rightarrow> ('f, 'v + pos) term" where
  "rencap D p (Var x) = Var (Inr p)"
| "rencap D p (Fun f ts) = (if D (f, length ts) then Var (Inr p)
     else Fun f (map (\<lambda>i. rencap D (p @ [i]) (ts ! i)) [0..<length ts]))"
  by pat_completeness auto
termination
  by (relation "measure (\<lambda>(D, p, t). size t)") (auto simp: size_nth_less)

text \<open>Definition 5.4.18.\<close>

definition EDG :: "('f, 'v) term rel \<Rightarrow> ('f, 'v) dp rel" where
  "EDG R = {(st, uv). st \<in> DP R \<and> uv \<in> DP R \<and>
     unifiable {(rencap (defined (lift_trs R)) [] (snd st), vmap Inl (fst uv))}}"

lemma not_defined_root_stable:
  assumes "\<And>l r x. (l, r) \<in> E \<Longrightarrow> l \<noteq> Var x" and "\<not> defined E (f, n)"
  shows "root_stable E f n"
  using assms unfolding root_stable_def defined_iff by blast

text \<open>If \<open>\<sigma>(t) \<rightarrow>\<^sup>* w\<close>, then \<open>REN(CAP(t))\<close> matches \<open>w\<close> (proof of Corollary 5.4.19).\<close>

lemma rencap_match:
  assumes lhs: "\<And>l r x. (l, r) \<in> E \<Longrightarrow> l \<noteq> Var x"
    and "(\<sigma> \<cdot> t, w) \<in> (rstep E)\<^sup>*" and "\<And>q. \<theta> (Inr (p @ q)) = vmap Inl (w |_ q)"
  shows "\<theta> \<cdot> rencap (defined E) p t = vmap Inl w"
  using assms(2,3)
proof (induct t arbitrary: p w)
  case (Var x)
  then show ?case using Var(2)[of "[]"] by simp
next
  case (Fun f ts)
  show ?case
  proof (cases "defined E (f, length ts)")
    case True
    then show ?thesis using Fun(3)[of "[]"] by simp
  next
    case False
    then have "root_stable E f (length ts)" by (rule not_defined_root_stable[rotated]) (use lhs in blast)
    with Fun(2) obtain ws where w: "w = Fun f ws" and len: "length ws = length ts"
      and ws: "\<And>i. i < length ts \<Longrightarrow> (\<sigma> \<cdot> (ts ! i), ws ! i) \<in> (rstep E)\<^sup>*"
      by (auto elim: rtrancl_rstep_root_stable)
    have args: "\<theta> \<cdot> rencap (defined E) (p @ [i]) (ts ! i) = vmap Inl (ws ! i)"
      if "i < length ts" for i
    proof (rule Fun(1))
      show "ts ! i \<in> set ts" using that by simp
      show "(\<sigma> \<cdot> (ts ! i), ws ! i) \<in> (rstep E)\<^sup>*" using ws[OF that] .
      show "\<theta> (Inr ((p @ [i]) @ q)) = vmap Inl (ws ! i |_ q)" for q
        using Fun(3)[of "i # q"] by (simp add: w)
    qed
    show ?thesis using False len args by (simp add: w) (intro nth_equalityI; simp)
  qed
qed

context TRS
begin

lemma lift_trs_lhs_not_Var: "(l, r) \<in> lift_trs R \<Longrightarrow> l \<noteq> Var x"
  using dp_ext_lhs_not_Var by blast

text \<open>The dependency graph is a subgraph of the estimated dependency graph.\<close>

lemma DG_subset_EDG: "DG R \<subseteq> EDG R"
proof
  fix e assume "e \<in> DG R"
  then obtain st uv \<sigma> \<tau> where e: "e = (st, uv)" and dp: "st \<in> DP R" "uv \<in> DP R"
    and red: "(\<sigma> \<cdot> snd st, \<tau> \<cdot> fst uv) \<in> (rstep (lift_trs R))\<^sup>*"
    unfolding DG_def by blast
  define \<theta> :: "('f dpsym, 'v + pos) subst" where
    "\<theta> = (\<lambda>x. case x of Inl y \<Rightarrow> vmap Inl (\<tau> y) | Inr q \<Rightarrow> vmap Inl ((\<tau> \<cdot> fst uv) |_ q))"
  have "\<theta> \<cdot> vmap Inl (fst uv) = vmap Inl (\<tau> \<cdot> fst uv)"
    by (rule subst_apply_vmap) (simp add: \<theta>_def)
  moreover have "\<theta> \<cdot> rencap (defined (lift_trs R)) [] (snd st) = vmap Inl (\<tau> \<cdot> fst uv)"
  proof (rule rencap_match[OF lift_trs_lhs_not_Var red])
    fix q
    show "\<theta> (Inr ([] @ q)) = vmap Inl (\<tau> \<cdot> fst uv |_ q)" unfolding \<theta>_def by simp
  qed
  ultimately have "\<theta> \<in> unifiers {(rencap (defined (lift_trs R)) [] (snd st), vmap Inl (fst uv))}"
    by (simp add: unifiers_def)
  with dp show "e \<in> EDG R" by (auto simp: EDG_def e unifiable_def)
qed

text \<open>Corollary 5.4.19.\<close>

corollary terminating_iff_afs_solvable_EDG:
  assumes "finite R"
  shows "is_terminating \<longleftrightarrow> (\<forall>P. cycle (EDG R) P \<longrightarrow> afs_solvable R P)"
  by (rule terminating_iff_afs_solvable_graph[OF assms DG_subset_EDG]) (auto simp: EDG_def)

end

subsection \<open>Example: applying Theorem 5.4.13 directly\<close>

text \<open>The TRS \<open>R = {f(s(x), y) \<rightarrow> f(x, s(y)), g(x) \<rightarrow> f(x, 0)}\<close> terminates. Its dependency
  pairs are \<open>P = (F(s(x), y), F(x, s(y)))\<close> and \<open>Q = (G(x), F(x, 0))\<close>. No arc of the dependency
  graph points to \<open>Q\<close>, so the only possible cycle is \<open>{P}\<close>. Every rewrite step preserves the
  number of symbols \<open>s\<close>, and in a chain of copies of \<open>P\<close> this number drops by one from
  \<open>\<sigma>\<^sub>i(x)\<close> to \<open>\<sigma>\<^sub>i\<^sub>+\<^sub>1(x)\<close>; hence there is no infinite chain, and Theorem 5.4.13 applies.
  (The example is not from the book.)\<close>

datatype ex_sym = ExF | ExG | ExS | ExZ

definition R_ex :: "(ex_sym, nat) term rel" where
  "R_ex = {(Fun ExF [Fun ExS [Var 0], Var 1], Fun ExF [Var 0, Fun ExS [Var 1]]),
           (Fun ExG [Var 0], Fun ExF [Var 0, Fun ExZ []])}"

interpretation R_ex: TRS R_ex
  by unfold_locales (auto simp: R_ex_def rewrite_rule_def)

text \<open>The number of symbols \<open>s\<close> of a term.\<close>

fun count_S :: "(ex_sym dpsym, 'v) term \<Rightarrow> nat" where
  "count_S (Var x) = 0"
| "count_S (Fun h ts) = (if h = Sym ExS then 1 else 0) + sum_list (map count_S ts)"

text \<open>Two terms whose instances all have the same number of \<open>s\<close>. This is a rewrite relation
  containing both rules (the two sides of each rule have the same number of \<open>s\<close>, and every
  variable occurs once on each side), so it contains \<open>\<rightarrow>\<^sub>R\<close> by Exercise 4.5.\<close>

definition same_count_S :: "(ex_sym dpsym, 'v) term rel" where
  "same_count_S = {(u, v). \<forall>\<tau>. count_S (\<tau> \<cdot> u) = count_S (\<tau> \<cdot> v)}"

lemma rewrite_relation_same_count_S: "rewrite_relation same_count_S"
  unfolding rewrite_relation_def compatible_ops_def closed_subst_def same_count_S_def
  by (auto simp flip: subst_compose_apply)

lemma lift_R_ex_same_count_S: "lift_trs R_ex \<subseteq> same_count_S"
  by (auto simp: R_ex_def fmap_trs_def same_count_S_def)

lemma rsteps_count_S:
  assumes "(u, v) \<in> (rstep (lift_trs R_ex))\<^sup>*"
  shows "count_S u = count_S v"
proof -
  have "rstep (lift_trs R_ex) \<subseteq> same_count_S"
    by (rule rstep_least[OF lift_R_ex_same_count_S rewrite_relation_same_count_S])
  then have "(u, v) \<in> same_count_S\<^sup>*" using assms rtrancl_mono by blast
  then show ?thesis
  proof (induct rule: rtrancl_induct)
    case (step v w)
    from step(2) have "count_S (Var \<cdot> v) = count_S (Var \<cdot> w)" unfolding same_count_S_def by blast
    with step(3) show ?case by simp
  qed simp
qed

definition P_ex :: "(ex_sym, nat) dp" where
  "P_ex = (Fun (Tup ExF) [Fun (Sym ExS) [Var 0], Var 1], Fun (Tup ExF) [Var 0, Fun (Sym ExS) [Var 1]])"

definition Q_ex :: "(ex_sym, nat) dp" where
  "Q_ex = (Fun (Tup ExG) [Var 0], Fun (Tup ExF) [Var 0, Fun (Sym ExZ) []])"

lemma DP_R_ex: "DP R_ex \<subseteq> {P_ex, Q_ex}"
proof
  fix st assume st_in: "st \<in> DP R_ex"
  obtain s t where st_eq: "st = (s, t)" by fastforce
  from st_in[unfolded st_eq] obtain f ss r g ts where s: "s = Fun (Tup f) (map lift ss)"
    and t: "t = Fun (Tup g) (map lift ts)"
    and rule: "(Fun f ss, r) \<in> R_ex" and sub: "r \<unrhd> Fun g ts" and def: "defined R_ex (g, length ts)"
    by (rule DPE)
  have st: "st = (Fun (Tup f) (map lift ss), Fun (Tup g) (map lift ts))"
    using st_eq s t by simp
  have defd: "g = ExF \<and> length ts = 2 \<or> g = ExG \<and> length ts = 1"
    using def unfolding defined_iff R_ex_def by auto
  from rule have "(f = ExF \<and> ss = [Fun ExS [Var 0], Var 1] \<and> r = Fun ExF [Var 0, Fun ExS [Var 1]]) \<or>
      (f = ExG \<and> ss = [Var 0] \<and> r = Fun ExF [Var 0, Fun ExZ []])"
    unfolding R_ex_def by auto
  then show "st \<in> {P_ex, Q_ex}"
  proof (elim disjE conjE)
    assume "f = ExF" "ss = [Fun ExS [Var 0], Var 1]" "r = Fun ExF [Var 0, Fun ExS [Var 1]]"
    with sub defd have "g = ExF" "ts = [Var 0, Fun ExS [Var 1]]"
      by (auto simp: supteq_iff_supt_or_eq Fun_supt_iff)
    with \<open>f = ExF\<close> \<open>ss = _\<close> show ?thesis unfolding st P_ex_def by simp
  next
    assume "f = ExG" "ss = [Var 0]" "r = Fun ExF [Var 0, Fun ExZ []]"
    with sub defd have "g = ExF" "ts = [Var 0, Fun ExZ []]"
      by (auto simp: supteq_iff_supt_or_eq Fun_supt_iff)
    with \<open>f = ExG\<close> \<open>ss = _\<close> show ?thesis unfolding st Q_ex_def by simp
  qed
qed

text \<open>No arc points to \<open>Q\<close>: both right-hand sides have root \<open>F\<close>, which is never rewritten at
  the root, so they never reduce to an instance of \<open>G(x)\<close>.\<close>

lemma no_arc_to_Q_ex: "(a, Q_ex) \<notin> DG R_ex"
proof
  assume "(a, Q_ex) \<in> DG R_ex"
  then obtain \<sigma> \<tau> where a: "a \<in> DP R_ex"
    and red: "(\<sigma> \<cdot> snd a, \<tau> \<cdot> fst Q_ex) \<in> (rstep (lift_trs R_ex))\<^sup>*"
    unfolding DG_def by blast
  from a DP_R_ex obtain ts where "snd a = Fun (Tup ExF) ts" by (auto simp: P_ex_def Q_ex_def)
  with red have red': "(Fun (Tup ExF) (map (\<lambda>t. \<sigma> \<cdot> t) ts), \<tau> \<cdot> fst Q_ex) \<in> (rstep (lift_trs R_ex))\<^sup>*"
    by simp
  have "root_stable (lift_trs R_ex) (Tup ExF) (length (map (\<lambda>t. \<sigma> \<cdot> t) ts))"
    by (rule root_stable_Tup) (rule R_ex.rewrite_rule_lhs)
  from rtrancl_rstep_root_stable[OF red' this] show False by (auto simp: Q_ex_def)
qed

lemma cycle_R_ex: "cycle (DG R_ex) C \<Longrightarrow> C \<subseteq> {P_ex}"
proof
  fix c assume cyc: "cycle (DG R_ex) C" and c: "c \<in> C"
  from cyc have "C \<subseteq> DP R_ex" by (rule cycle_DG_subset)
  with c DP_R_ex have "c = P_ex \<or> c = Q_ex" by blast
  moreover have "c \<noteq> Q_ex"
  proof
    assume "c = Q_ex"
    with cyc c have "(Q_ex, Q_ex) \<in> (DG R_ex \<inter> C \<times> C)\<^sup>+" unfolding cycle_def by blast
    then obtain b where "(b, Q_ex) \<in> DG R_ex" by (blast elim: tranclE)
    with no_arc_to_Q_ex show False by blast
  qed
  ultimately show "c \<in> {P_ex}" by blast
qed

text \<open>In a chain of copies of \<open>P\<close>, \<open>\<sigma>\<^sub>i(x) \<rightarrow>\<^sup>* s(\<sigma>\<^sub>i\<^sub>+\<^sub>1(x))\<close> in the first arguments, so the
  number of \<open>s\<close> drops by one at each step: \<open>n\<^sub>0 = k + n\<^sub>k\<close> for all \<open>k\<close>, which is impossible.\<close>

lemma no_chain_P_ex: "\<not> dp_chain R_ex {P_ex} ch \<sigma>"
proof
  assume chain: "dp_chain R_ex {P_ex} ch \<sigma>"
  have step: "count_S (\<sigma> i 0) = Suc (count_S (\<sigma> (Suc i) 0))" for i
  proof -
    from dp_chainD[OF chain] have "ch i = P_ex" "ch (Suc i) = P_ex"
      and red: "(\<sigma> i \<cdot> snd (ch i), \<sigma> (Suc i) \<cdot> fst (ch (Suc i))) \<in> (rstep (lift_trs R_ex))\<^sup>*"
      by auto
    then have red': "(Fun (Tup ExF) [\<sigma> i 0, Fun (Sym ExS) [\<sigma> i 1]],
        Fun (Tup ExF) [Fun (Sym ExS) [\<sigma> (Suc i) 0], \<sigma> (Suc i) 1]) \<in> (rstep (lift_trs R_ex))\<^sup>*"
      by (simp add: P_ex_def)
    have "root_stable (lift_trs R_ex) (Tup ExF) (length [\<sigma> i 0, Fun (Sym ExS) [\<sigma> i 1]])"
      by (rule root_stable_Tup) (rule R_ex.rewrite_rule_lhs)
    from rtrancl_rstep_root_stable[OF red' this]
    have "(\<sigma> i 0, Fun (Sym ExS) [\<sigma> (Suc i) 0]) \<in> (rstep (lift_trs R_ex))\<^sup>*"
      by (metis length_Cons list.size(3) nth_Cons_0 term.inject(2) zero_less_Suc)
    from rsteps_count_S[OF this] show ?thesis by simp
  qed
  have "count_S (\<sigma> 0 0) = k + count_S (\<sigma> k 0)" for k
  proof (induct k)
    case (Suc k)
    then show ?case using step[of k] by simp
  qed simp
  from this[of "Suc (count_S (\<sigma> 0 0))"] show False by simp
qed

theorem R_ex_terminating: "R_ex.is_terminating"
proof -
  have "finite R_ex" by (simp add: R_ex_def)
  moreover have "\<forall>C. cycle (DG R_ex) C \<longrightarrow> (\<nexists>ch \<sigma>. dp_chain R_ex C ch \<sigma>)"
  proof (intro allI impI notI)
    fix C assume "cycle (DG R_ex) C" and "\<exists>ch \<sigma>. dp_chain R_ex C ch \<sigma>"
    then obtain ch \<sigma> where "dp_chain R_ex C ch \<sigma>" and "C \<subseteq> {P_ex}" using cycle_R_ex by blast
    then have "dp_chain R_ex {P_ex} ch \<sigma>" by (rule dp_chain_mono[rotated])
    with no_chain_P_ex show False by blast
  qed
  ultimately show ?thesis using R_ex.terminating_iff_no_cycle_chain by blast
qed

end
