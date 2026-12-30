module

public import PeakReview.Proofs.MixM1.Part0000

/-! Mixed root 1, leaves 19478 through 39438 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M1

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_llllllrlrlrllllrlrrrl : start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.l.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1d4d5ea2d330cd3534e99a6e4e8d873666d0cd69ab618e5a35635ce19b38e9c351d5b0b56c6ada11d5b0b9d13506b5356b41aab6c669e29a3556cd8d34e714d0d1ab58d5acd0ce991d3a8ad0d5ae4e2b279551596d3b0e70b59c4e9c53a9d454e66973349b4e8dc2d71c46cd368d99b433a713543656a66aa6b4d95a35d1b172983569356b2d3531d544d5ad1d453aaa74543a9d0
  decide +kernel

theorem part_llllllrlrlrllllrlrrrr : start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.l.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x74e33b1c74c35cc3974c6358f5a31c74e1b693e90ec70738e7074e3b1d0f41cae998e8e90d5d2b1ad4e3a635b29d1bc4c19e2e9c4cd36e16b68e709b46bd130dc57299aa6cad94e54d5a6b45a60e91d5ad0b56a7511d9733433a99351ae2cd399749ca35aa6b46ba6e1386b4d6a8f16b8e709e40e4d9ce174f0e6272e9b847a8b5a9ab6684e1aad536c5b8e6239ada16b368e69b609af5106ab54d95ca369b474e16b68e26a35a6ab546d3c39c2da71ce13a71681b348e9b34e99a19b34da668d5aad08e9d334dea266c19d3335d5a899b0d565ab5356a2ea533431ea2ea50356cc6ad59a0
  decide +kernel

theorem part_llllllrlrlrllllrlrrr : start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.l.r.l.r.r.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.l.r.l.r.r.r (by decide +kernel) part_llllllrlrlrllllrlrrrl part_llllllrlrlrllllrlrrrr

theorem part_llllllrlrlrllllrlrr : start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.l.r.l.r.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.l.r.l.r.r (by decide +kernel) part_llllllrlrlrllllrlrrl part_llllllrlrlrllllrlrrr

theorem part_llllllrlrlrllllrlr : start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.l.r.l.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.l.r.l.r (by decide +kernel) part_llllllrlrlrllllrlrl part_llllllrlrlrllllrlrr

theorem part_llllllrlrlrllllrl : start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.l.r.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.l.r.l (by decide +kernel) part_llllllrlrlrllllrll part_llllllrlrlrllllrlr

theorem part_llllllrlrlrllllrr : start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.l.r.r.ok := by
  apply Work.checked _ 0x72e33d3aa1c761b0d68eb5870da36cd8d7266d077075b1d2ba5a187638e86d726738dc39c70c3b94cdd181accd66c1b7a269b3b361368386bb133ad1c0
  decide +kernel

theorem part_llllllrlrlrllllr : start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.l.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.l.r (by decide +kernel) part_llllllrlrlrllllrl part_llllllrlrlrllllrr

theorem part_llllllrlrlrllll : start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.l (by decide +kernel) part_llllllrlrlrlllll part_llllllrlrlrllllr

theorem part_llllllrlrlrlllr : start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.r.ok := by
  apply Work.checked _ 0x6aea59a35a8cd8d9669ad3586b91d4c752c399b1ea4e360
  decide +kernel

theorem part_llllllrlrlrlll : start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.l.l.l (by decide +kernel) part_llllllrlrlrllll part_llllllrlrlrlllr

theorem part_llllllrlrlrllrll : start.l.l.l.l.l.l.r.l.r.l.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x733748d696b49ad28da8dab49ad2d64d696b4868
  decide +kernel

theorem part_llllllrlrlrllrlrll : start.l.l.l.l.l.l.r.l.r.l.r.l.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x6ba2e55d13637465a9ab5728d6ae66c43b60b56a72b51cb4d6968766c11bb23c363751eb21e90f4356ae731b11bd486ead48e1ad728db56436d64705b4d8b5a4d9b31b616d235d26ab652d0d5d4a6356a72b51acb56c4d69b16ac86ae4da697236086bad91e8731ea385d4adca48e9732e71c8baa41e8f439c3a8db51ba3d06f05ad9365a8d6a6ad1b4e5a0db4d608d699e8e39c397382dab45d386cb66106b4d9a1b52ad35699c5c8da95b53728d1d1d26acad5a9cad468a3a9366ad1d46e1a9ad31ab4d63569a36b0b5a46ae99435740
  decide +kernel

theorem part_llllllrlrlrllrlrlr : start.l.l.l.l.l.l.r.l.r.l.r.l.l.r.l.r.l.r.ok := by
  apply Work.checked _ 0x1bc2e71ce0dc5ad1b371c3366c6b603d1c78f06ccd86ba6673346ad40e72d4f4b5036b269ab1b56ad88e8ea7039b619ad9c1b6c334db3619a1e2d9395ca35ad9c46dca36d99b106d8db6641ad9a6d81b32d96e388d5abc51ab2e5ce39368836c6ad6cc82dc716d8e26d8e2da711caf14ec5728e669b45b36364d9b309b36364d9b342d999b441b363665b389b4e2d99041bc5e61cae5072d38dd25c9cb906d9b0cd9b0db3466cd836cd865b5a32397272d1cae51b336636716c8d66ad1cad694366c6b4d65a0da69b60d69a6b4d86ad0d9c5b26ccb46acd53a57286cd8d65a6cb416acd6988372d98e5b0e5728365a71cb4b64d96c80
  decide +kernel

theorem part_llllllrlrlrllrlrl : start.l.l.l.l.l.l.r.l.r.l.r.l.l.r.l.r.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.l.l.r.l.r.l (by decide +kernel) part_llllllrlrlrllrlrll part_llllllrlrlrllrlrlr

theorem part_llllllrlrlrllrlrrl : start.l.l.l.l.l.l.r.l.r.l.r.l.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x6b4d6a3635ab51d68eb41b6ad416ab5a99ac6ce911ab93a35cb62d6c46f2979487386b95ca39734d8b9a6c436cb91d816ad94d2d69ab1cad6946d488738ba4ba3e5286cce4b572b946d5a8dad2d6906d6ad416ad3568d6a6d436ad508dd638ceb470b5a41ad86ab695d28b556b4b463a1d2d3ac66b5d896bb126b0e85d6a926ba4a3a8d96ba70c66b931ad2d39d1ce16ce8dc709ae92e96b98c43d2d30d66b16ccd68b71c6e38e7046b3596b626f4902e5a69ada62d3ad49466b35a2d9c4d9c6d4b69a173235672a135d31d1add2e9898ec16ae959d6a4a921ae5d895a835a8d5e92b3aa5490
  decide +kernel

theorem part_llllllrlrlrllrlrrrllll : start.l.l.l.l.l.l.r.l.r.l.r.l.l.r.l.r.r.r.l.l.l.l.ok := by
  apply Work.checked _ 0x1caab569b296a8
  decide +kernel

theorem part_llllllrlrlrllrlrrrlllrl : start.l.l.l.l.l.l.r.l.r.l.r.l.l.r.l.r.r.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x6d9b0e366c36b471b360dc719b38c738b9c46b336635c9748dc716c9acb5b42e906cd8d9c69acd1b638b5906cb535c86cccd96355aa366c6ad4356b036cd8716d4e272b94d8e716c9ab6b0b4732d3594366c74e2d93996c8363569a9b34d5a10d69acb46b546d6ca1ab61ad8e1ab35a56336669d2d1b38b4e5b31686b950ea3ad246b2d3658d56a8dcad42d693a55ca96ce2d35ac535969d28e55a85d20
  decide +kernel

theorem part_llllllrlrlrllrlrrrlllrr : start.l.l.l.l.l.l.r.l.r.l.r.l.l.r.l.r.r.r.l.l.l.r.r.ok := by
  apply Work.checked _ 0x6ce33598e716c8d69ca6ce2d35b14366c6ccd98d9c5b20d969ae4356a6b46b4d686b4396c5d274a6b8db0ba4d6a51ad51b38b671396e871ad239c5ce26d63730b5a43a5c99b2d62e4e941ad51ab566a988e56a6c738b4d694d59ca1b3639c5c9b2d06c6ab5a689ce2e4e5355a35395a9ce2e46cd51ab62b535950e3aaa435ca96ccd9674a3686749d929cab2d96729cad462b50
  decide +kernel

theorem part_llllllrlrlrllrlrrrlllr : start.l.l.l.l.l.l.r.l.r.l.r.l.l.r.l.r.r.r.l.l.l.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.l.l.r.l.r.r.r.l.l.l.r (by decide +kernel) part_llllllrlrlrllrlrrrlllrl part_llllllrlrlrllrlrrrlllrr

theorem part_llllllrlrlrllrlrrrlll : start.l.l.l.l.l.l.r.l.r.l.r.l.l.r.l.r.r.r.l.l.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.l.l.r.l.r.r.r.l.l.l (by decide +kernel) part_llllllrlrlrllrlrrrllll part_llllllrlrlrllrlrrrlllr

theorem part_llllllrlrlrllrlrrrllrl : start.l.l.l.l.l.l.r.l.r.l.r.l.l.r.l.r.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x6d93d23364ea6d919cc8
  decide +kernel

theorem part_llllllrlrlrllrlrrrllrrlll : start.l.l.l.l.l.l.r.l.r.l.r.l.l.r.l.r.r.r.l.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x738e2d9c5b4e23671733626e38b9c7384db61c5cd8dad0d9b820db32d9c5b70e20b6c716d8e26d38b69c46ce2e5ce135c5ad236d1c5b3636a3666b426b2d6906dc716ce26e6c38b67104e67316b49ce8dc2d9b361b704e96b4e8d71d086b4b35d25ad8e8d731d09e906ce2d9b136716d8e26b62d9b46d8435b166b62dc6b61ce1374ba4816d8d6c366e0b66c6d1b3684e96d3a16ad9a48d9b33686d9b05b336b09b3635a3671b342eb2435d25d269ad4b666cd1a8ae94371c5b68e26ce8e70ba6c6b46cda846d8e2da713673361b9b05b358db0873a39c2da5b3135d25d69239b1b3587339b05aad989ad2d9a6a2ea408
  decide +kernel

theorem part_llllllrlrlrllrlrrrllrrllr : start.l.l.l.l.l.l.r.l.r.l.r.l.l.r.l.r.r.r.l.l.r.r.l.l.r.ok := by
  apply Work.checked _ 0x1b2d6ce235c9d3c839adb20ecd8359672b56cc5d21ae86b4d5c9cce2e67310d6b5b17481d6c0
  decide +kernel

theorem part_llllllrlrlrllrlrrrllrrll : start.l.l.l.l.l.l.r.l.r.l.r.l.l.r.l.r.r.r.l.l.r.r.l.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.l.l.r.l.r.r.r.l.l.r.r.l.l (by decide +kernel) part_llllllrlrlrllrlrrrllrrlll part_llllllrlrlrllrlrrrllrrllr

theorem part_llllllrlrlrllrlrrrllrrlr : start.l.l.l.l.l.l.r.l.r.l.r.l.l.r.l.r.r.r.l.l.r.r.l.r.ok := by
  apply Work.checked _ 0x1cdb0cece0e716ce33b1c46ccb5a4d999ad89b363c2dc66cf041b6365ccce71e106cd66d036d871a6d9b0e34732d8dc785cce62732e64d9c5b4e8836c6ce2e65cc836395ca6c6d38ba7135ad86d85ad9b0db308e65cc9b4e8b69d106cd8e9c5d389ccb9906c0
  decide +kernel

theorem part_llllllrlrlrllrlrrrllrrl : start.l.l.l.l.l.l.r.l.r.l.r.l.l.r.l.r.r.r.l.l.r.r.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.l.l.r.l.r.r.r.l.l.r.r.l (by decide +kernel) part_llllllrlrlrllrlrrrllrrll part_llllllrlrlrllrlrrrllrrlr

theorem part_llllllrlrlrllrlrrrllrrrl : start.l.l.l.l.l.l.r.l.r.l.r.l.l.r.l.r.r.r.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x72ceb49c3356b49b5936b621ae90dd0e66bd28c636c673a16bd189b5b0db0b5b3361b66135b1d1b8ec16ce3a3671ad821d2cec5ad98e85d8b66cc7427a4bd241ce3c2f1c7384d9c5b4e26cec370b66ccd86d98435cc5ad26d8f30e782d9b1ad986cdb04ec6763a16b663399b3874205b4e8d9c2d96b13a5ad8c5da48d6b361b6616ad89b38b666b42e90e959ad6a4a8dc716ce26d8e8d9b60b699b3611b4e2d9c4d6ccd86d985ab68872e62d693d25369ad46cda1749acb59ad128274b3a5d3174b5b189e90ec366c5a74cf1d0b66c6b61b38d7304dd2e9886b5e92703635675a4a974b5b1d0bad24e94d9b19b38d9a17549d6928d6a860
  decide +kernel

theorem part_llllllrlrlrllrlrrrllrrrr : start.l.l.l.l.l.l.r.l.r.l.r.l.l.r.l.r.r.r.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1ccb66b2ec710d5b2e689ad9c4e5accd98836c6ce2d99ad8ec20d9acd8369d85ab589ab638e9366c6d85acd988752cdad2d0732e69b44d9c66ce627638b66c6da10d66d1749d2d39c66cd85ae6206b4d6b03996c78e2e6e1ce13997326ce2da7106d8dc71732e641b1cae53639c5ce26b5b0db30b5ac6d84732e5369c5b4e20d9b1d38b9c4e65cc8361b8f0b66c4d96c9ccb990e67385ad26e370b6cc6e6135a5acd7083996e389b365b21cf0e70b66c4d9c5b4e26cd8b6b1b610358e9c5ce26d368b69b446cb53996c86b3399b60b59733135c968dac6e616b49ab5a8a1cae539c5ce2366cb50d6cd86e616b66c36cc26b3a366d0b597335a11b4e2da7136cc6e616b6206c0
  decide +kernel

theorem part_llllllrlrlrllrlrrrllrrr : start.l.l.l.l.l.l.r.l.r.l.r.l.l.r.l.r.r.r.l.l.r.r.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.l.l.r.l.r.r.r.l.l.r.r.r (by decide +kernel) part_llllllrlrlrllrlrrrllrrrl part_llllllrlrlrllrlrrrllrrrr

theorem part_llllllrlrlrllrlrrrllrr : start.l.l.l.l.l.l.r.l.r.l.r.l.l.r.l.r.r.r.l.l.r.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.l.l.r.l.r.r.r.l.l.r.r (by decide +kernel) part_llllllrlrlrllrlrrrllrrl part_llllllrlrlrllrlrrrllrrr

theorem part_llllllrlrlrllrlrrrllr : start.l.l.l.l.l.l.r.l.r.l.r.l.l.r.l.r.r.r.l.l.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.l.l.r.l.r.r.r.l.l.r (by decide +kernel) part_llllllrlrlrllrlrrrllrl part_llllllrlrlrllrlrrrllrr

theorem part_llllllrlrlrllrlrrrll : start.l.l.l.l.l.l.r.l.r.l.r.l.l.r.l.r.r.r.l.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.l.l.r.l.r.r.r.l.l (by decide +kernel) part_llllllrlrlrllrlrrrlll part_llllllrlrlrllrlrrrllr

theorem part_llllllrlrlrllrlrrrlr : start.l.l.l.l.l.l.r.l.r.l.r.l.l.r.l.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1e2e71c36d856d9b0a395e2d8ec51ada8da6c39ba0f19ce0dc65ce2e711ab95ca35b16d8e70d9d82db1ce1b36106e578aec505b8e2d9c4e717388d5a9cad1ad2e4da69b31720dab53b15a820de2d98e57283745b89cb436cd85b386cb586d9b0ad946e38db29c6da8359d0d67468da71cad4cdab416ce886e5b31ae1cad41b4d8b5365a0
  decide +kernel

theorem part_llllllrlrlrllrlrrrl : start.l.l.l.l.l.l.r.l.r.l.r.l.l.r.l.r.r.r.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.l.l.r.l.r.r.r.l (by decide +kernel) part_llllllrlrlrllrlrrrll part_llllllrlrlrllrlrrrlr

theorem part_llllllrlrlrllrlrrrr : start.l.l.l.l.l.l.r.l.r.l.r.l.l.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x73368ec359ae60d69acd366876740d699c8f26e86ab3a983a6674e39872eb94706b4e874e8ba95b6638e91af2947486b1e398f0dad9a1d686d8db60399ce1ccf18399ce1ad1b3a63b0d6cd1b4749b8d8db1c0e56cd1ae640d5cc9cb91d31b5a9d180d7499ba631ab9998d6b5a9d120
  decide +kernel

theorem part_llllllrlrlrllrlrrr : start.l.l.l.l.l.l.r.l.r.l.r.l.l.r.l.r.r.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.l.l.r.l.r.r.r (by decide +kernel) part_llllllrlrlrllrlrrrl part_llllllrlrlrllrlrrrr

theorem part_llllllrlrlrllrlrr : start.l.l.l.l.l.l.r.l.r.l.r.l.l.r.l.r.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.l.l.r.l.r.r (by decide +kernel) part_llllllrlrlrllrlrrl part_llllllrlrlrllrlrrr

theorem part_llllllrlrlrllrlr : start.l.l.l.l.l.l.r.l.r.l.r.l.l.r.l.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.l.l.r.l.r (by decide +kernel) part_llllllrlrlrllrlrl part_llllllrlrlrllrlrr

theorem part_llllllrlrlrllrl : start.l.l.l.l.l.l.r.l.r.l.r.l.l.r.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.l.l.r.l (by decide +kernel) part_llllllrlrlrllrll part_llllllrlrlrllrlr

theorem part_llllllrlrlrllrr : start.l.l.l.l.l.l.r.l.r.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1b69c4e2d9c5ad36689b34da2c6d38b665c86c35c5acb689ac6b2d16ab596688da9c69acd36239d6471cec8e0
  decide +kernel

theorem part_llllllrlrlrllr : start.l.l.l.l.l.l.r.l.r.l.r.l.l.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.l.l.r (by decide +kernel) part_llllllrlrlrllrl part_llllllrlrlrllrr

theorem part_llllllrlrlrll : start.l.l.l.l.l.l.r.l.r.l.r.l.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.l.l (by decide +kernel) part_llllllrlrlrlll part_llllllrlrlrllr

theorem part_llllllrlrlrlrlll : start.l.l.l.l.l.l.r.l.r.l.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1b362d35b16366c5b46cd8b0d9a6cd86b35685a6a6ad632b1b36399b0d5a6ab42d3535a6b46ad6169a0
  decide +kernel

theorem part_llllllrlrlrlrllrllll : start.l.l.l.l.l.l.r.l.r.l.r.l.r.l.l.r.l.l.l.l.ok := by
  apply Work.checked _ 0x1acd8dc731b36703b3983b361c36cd3a66c1d6c1e8c35b638759b0766c386b8d9c731b36a0ecd83b3618369b61b63b06b58d86cd98db360ec760d66ad11d3743356b451ad4e669b3360f0d99a6cce61ab4d99a1a396a1ce39c3669b1b0ec71cc6ad388d9b474ec19ad368a3669b46ce398d9b381d4c6cd8d698d9b3683669b31b3660d5ad11b56b43356b450399b1ccd86ab4d56a83666cc6cd986ccd98d6cc19b38a69b34d9b0d569ab34334d1b2e934d34d66c6d86b39535aa19a686b536a3a742ad66ad1d1539556ad53a8d62a18
  decide +kernel

theorem part_llllllrlrlrlrllrlllrl : start.l.l.l.l.l.l.r.l.r.l.r.l.r.l.l.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x6dc5d88dcb90d9ce1d86d8ec1b36363666b1b41b4cda4d50e6d866cd9b0c7398dc366cd86d81b366c3366cd8635b31c6b66381ad8d72372635b1b63c8366cd1b4ce6698e5a1ccd9b1b4b5a40d9a6cd1acd359a0d99a9b4b4c6b666a1b3535a5a635b33060dad1b1b638d6cd1d0e5d26ccd69c0e972683729b1d8e398d69d1a3a546cd8cdb18d9935b19d8c732366c6b4d46cd9ad06cd366366cd06b35a26ad536a3569d421b335b1d1b4c6ad946d0365ad3169a9ab63668b4d46b353a5a6a1aaad5355aa0
  decide +kernel

theorem part_llllllrlrlrlrllrlllrr : start.l.l.l.l.l.l.r.l.r.l.r.l.r.l.l.r.l.l.l.r.r.ok := by
  apply Work.checked _ 0x771c39b61b61b38db1b46cd80db61c73c3706cd9b0db9c4e0db1b5ab903a74cda700d7c46d8db0e371c6b9c6e00da9cce6399c61b53b1c731b363621b2db1364d6c5b62732366ac6da1b363670d9b3606cd89b3635a6b4366cd68366c6cd1b366c0e673106d4da8d99b631ab646b6336c6356b2039c73871cc73398ce61cb8e6399c67306cb4d65b235a56ad628d9a9ad0d9b1acb3546cd8d5b280
  decide +kernel

theorem part_llllllrlrlrlrllrlllr : start.l.l.l.l.l.l.r.l.r.l.r.l.r.l.l.r.l.l.l.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.l.r.l.l.r.l.l.l.r (by decide +kernel) part_llllllrlrlrlrllrlllrl part_llllllrlrlrlrllrlllrr

theorem part_llllllrlrlrlrllrlll : start.l.l.l.l.l.l.r.l.r.l.r.l.r.l.l.r.l.l.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.l.r.l.l.r.l.l.l (by decide +kernel) part_llllllrlrlrlrllrllll part_llllllrlrlrlrllrlllr

theorem part_llllllrlrlrlrllrllr : start.l.l.l.l.l.l.r.l.r.l.r.l.r.l.l.r.l.l.r.ok := by
  apply Work.checked _ 0x73972db1c0f0f47a878f035c731ce38e3ab6461b8e730765358e719ca3656cc9b62b947334dc2cd5a9d14399b3958d9a039c6d9748d87986ea8e346ccd4da669aaa366d34356a9ad40fc706e1cb93b3636c0f387078dd91e6381adcb708d9ad5a4366c7643d47a86e3506d33a63699d30e7156a9caad506e534d4ec71cc6ce26a9ad28e5b3350d6a56a35b10
  decide +kernel

theorem part_llllllrlrlrlrllrll : start.l.l.l.l.l.l.r.l.r.l.r.l.r.l.l.r.l.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.l.r.l.l.r.l.l (by decide +kernel) part_llllllrlrlrlrllrlll part_llllllrlrlrlrllrllr

theorem part_llllllrlrlrlrllrlrll : start.l.l.l.l.l.l.r.l.r.l.r.l.r.l.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x759b343d0d3963a6cd399b075b075b0c75ac3343a6d36866b4d9a3589a9ea2e94c6b68db1b60f0d9a6cd9874e87523974a3ab5a19ab5a3a89a8359b346b50d66b46ad685d296aa7334d99b0d669b33583366c534d5ac6b585a4752ab4d69ad1c55d4aa18
  decide +kernel

theorem part_llllllrlrlrlrllrlrlrll : start.l.l.l.l.l.l.r.l.r.l.r.l.r.l.l.r.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x74d6b0b4cd5359ad1acd366685a6a74e8b4c3a5569ad2ab550
  decide +kernel

theorem part_llllllrlrlrlrllrlrlrlrl : start.l.l.l.l.l.l.r.l.r.l.r.l.r.l.l.r.l.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1b366c36cd836c760d9a6b1b6361b0d9b346d9b07386ad9a2366cc6cd986d3687526ad9a8d88d66b46e2b4d46cd8d95b29b8ad06cd354d9b1b3506ad9a26ab669aa3aa31ab5668ea2d0ec71cc6cd8da347638d366c711b366c36cd83b1d83569ad1b0da9b51ce11b3635a6ab54366cd68366c6cd86cd9b03669b384d9b1ad3546cd9ad06b4d4d6cd06b623666a9b34d56a61ab4d99a87526ab568ea20
  decide +kernel

theorem part_llllllrlrlrlrllrlrlrlrrl : start.l.l.l.l.l.l.r.l.r.l.r.l.r.l.l.r.l.r.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x6cdb0ec36c760d6c731b3706cd8d9b0d9b0366cd8761b63b06cd366a35b0d9a6cd1ad80d9b1ad63a1ce39b1ad06cd8d9b0d9b3606cd366c36669b33581b34d9a6a399ccd43669b346cd9a0d9b10db1b2dc986bb18f886d8db1ae906b4d9b0e6699ccd31ce70cd746e18399b3635a67334c06cd399b0d99ac6cd8d981b36367266cd30db1c6c9e8a366c6cd8d6c66c8366cd1b34cd939c51b366c7334cd9035666ccd586b33666b01e4cd8d749d1d30e56a9a6b4c6cd8d6a3b16b389835a9ad60f1699a6b4cd69353c561aaccd699cab060
  decide +kernel

theorem part_llllllrlrlrlrllrlrlrlrrr : start.l.l.l.l.l.l.r.l.r.l.r.l.r.l.l.r.l.r.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x6e36c36ac72e90dc6d8d5ab0366c6cd9b06cd9b03a66c6ce8e986cd8d98d9b1b340e71b386acd58e568738d9b1ab35606cd8d9ad0d9b3606b4cd366a6b4c36669b34d980d699d31b8e8da61b3635a6366c733506ad6356b41ad335399a72b4c36669b34d983a43789c6c6ad72637623e261b2cd963a5cc8f45c9a8d59b1b2ce6586b639c335b1b863ac5d3881ab58d5b3341e2b3367266c9d38a78a8e5596cd39539c543a9d41ab668d56b4cd0cea7510
  decide +kernel

theorem part_llllllrlrlrlrllrlrlrlrr : start.l.l.l.l.l.l.r.l.r.l.r.l.r.l.l.r.l.r.l.r.l.r.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.l.r.l.l.r.l.r.l.r.l.r.r (by decide +kernel) part_llllllrlrlrlrllrlrlrlrrl part_llllllrlrlrlrllrlrlrlrrr

theorem part_llllllrlrlrlrllrlrlrlr : start.l.l.l.l.l.l.r.l.r.l.r.l.r.l.l.r.l.r.l.r.l.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.l.r.l.l.r.l.r.l.r.l.r (by decide +kernel) part_llllllrlrlrlrllrlrlrlrl part_llllllrlrlrlrllrlrlrlrr

theorem part_llllllrlrlrlrllrlrlrl : start.l.l.l.l.l.l.r.l.r.l.r.l.r.l.l.r.l.r.l.r.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.l.r.l.l.r.l.r.l.r.l (by decide +kernel) part_llllllrlrlrlrllrlrlrll part_llllllrlrlrlrllrlrlrlr

theorem part_llllllrlrlrlrllrlrlrrl : start.l.l.l.l.l.l.r.l.r.l.r.l.r.l.l.r.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x6ce63393a58f19e386731ad8b435a56ad629a9ad31ad2cd96c963574a35b29a0
  decide +kernel

theorem part_llllllrlrlrlrllrlrlrrrl : start.l.l.l.l.l.l.r.l.r.l.r.l.r.l.l.r.l.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1b63b0ec760e6731b0d9b361b66c1d8ec1b36366c30da6d86d8db06b58d86cd98d9b360ec760d66b460d9b2c6cd5a1b36366c366c6cd81ad89b363656ca6b50d9b1aad35b28366c6cd61b36366c0d9a6ce11ab5399b1b3398336669b33986ad3666860e6731b331d8e398d9b1b11b63b0ec760d99b31b0d9b361b66c1d8ec1b34d9b086cdb236c366c6cd86cd9b035a4d9b1ad35a1b369b41b36366c366cd81ccd88d69b346ce366366c6cc1d26cd8d698d9b1ad30d9a6b1b363660d5ac40
  decide +kernel

theorem part_llllllrlrlrlrllrlrlrrrr : start.l.l.l.l.l.l.r.l.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1cd8d9b60d9b36c0db61e86dc36c0db387986b9b0db307673035a7c87c6386d36c373709e0738f470763a3cc760eb40db61c6d8db839b81b36c35b3836c6cd9b03a6d38db1d01b36c35ad276e20db1b36e503b1e1b63c0db64c761ad9d0fa4c1d9b00
  decide +kernel

theorem part_llllllrlrlrlrllrlrlrrr : start.l.l.l.l.l.l.r.l.r.l.r.l.r.l.l.r.l.r.l.r.r.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.l.r.l.l.r.l.r.l.r.r.r (by decide +kernel) part_llllllrlrlrlrllrlrlrrrl part_llllllrlrlrlrllrlrlrrrr

theorem part_llllllrlrlrlrllrlrlrr : start.l.l.l.l.l.l.r.l.r.l.r.l.r.l.l.r.l.r.l.r.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.l.r.l.l.r.l.r.l.r.r (by decide +kernel) part_llllllrlrlrlrllrlrlrrl part_llllllrlrlrlrllrlrlrrr

theorem part_llllllrlrlrlrllrlrlr : start.l.l.l.l.l.l.r.l.r.l.r.l.r.l.l.r.l.r.l.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.l.r.l.l.r.l.r.l.r (by decide +kernel) part_llllllrlrlrlrllrlrlrl part_llllllrlrlrlrllrlrlrr

theorem part_llllllrlrlrlrllrlrl : start.l.l.l.l.l.l.r.l.r.l.r.l.r.l.l.r.l.r.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.l.r.l.l.r.l.r.l (by decide +kernel) part_llllllrlrlrlrllrlrll part_llllllrlrlrlrllrlrlr

theorem part_llllllrlrlrlrllrlrrl : start.l.l.l.l.l.l.r.l.r.l.r.l.r.l.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1bb370370e9b636c1d9b075b0c376c7606e1b38ec760f336703b3870371c6ccd69d48dc86e366d26b39724366cd903a66c74ce61ab4f156a839c5b3589ce29b8a6cd8d9cc369b60e9359ac5346ad66b1354d94d9b31cd98763b06b626b368a6a1ab5a54d6ca4748
  decide +kernel

theorem part_llllllrlrlrlrllrlrrrl : start.l.l.l.l.l.l.r.l.r.l.r.l.r.l.l.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x6e6d86d8763836cd9a368ec70395b33663666cc36b46d81cad69ab46cd80db61e1d8e1b363670dc6cd8366c6cd86cd9b01b66c3a3b18d9a6cd1ccd9a1b34d9a366cd01b4d9b0d9b360db1b60e669b33986ccd4d9a6cc0d9b346cd9a1b63b06b4d68d680dcb4db1c76381b57286d9b1c6cd8e0dad3369836cd871cc6ccd98d9b30d9a6cd1ad9a076638e635a746b80399cc6cdb46d84d6d8ec235a6d3689b21af29e50d9b39724d40e66c6cd87334d69a8d9a6cd419ad368d9c26cd8a9b34d9a36669b34d983366c5351b335a63354d9b15366c6c6cd36635a19b2a6a86d4ea2ad5a6ad154e7156ad4e8aa0
  decide +kernel

theorem part_llllllrlrlrlrllrlrrrr : start.l.l.l.l.l.l.r.l.r.l.r.l.r.l.l.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x76c70e5b4db0ec780db1c73636e0d9cd81b9b0dce0d6c6d3a36c6d00f38e6721adb1c36c71b3368e6c6d86ce6c00d9b9935ce39c21b35b3626ce673841e8f50d6e646b5b362036b61b686d8d6d81c7a6b60c7a38db47833987370e70e3ad8d9b0636d86e1cf071dad0c1d3a356b44db26d91ab5688e7466d4da88e669ccd859b334d9a6cc2c74aea50e71ccd39cc274e356a6d4474e8cda9d44738d8e70b56b1366c6cd1b3616ad62356b459acd5a280
  decide +kernel

theorem part_llllllrlrlrlrllrlrrr : start.l.l.l.l.l.l.r.l.r.l.r.l.r.l.l.r.l.r.r.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.l.r.l.l.r.l.r.r.r (by decide +kernel) part_llllllrlrlrlrllrlrrrl part_llllllrlrlrlrllrlrrrr

theorem part_llllllrlrlrlrllrlrr : start.l.l.l.l.l.l.r.l.r.l.r.l.r.l.l.r.l.r.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.l.r.l.l.r.l.r.r (by decide +kernel) part_llllllrlrlrlrllrlrrl part_llllllrlrlrlrllrlrrr

theorem part_llllllrlrlrlrllrlr : start.l.l.l.l.l.l.r.l.r.l.r.l.r.l.l.r.l.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.l.r.l.l.r.l.r (by decide +kernel) part_llllllrlrlrlrllrlrl part_llllllrlrlrlrllrlrr

theorem part_llllllrlrlrlrllrl : start.l.l.l.l.l.l.r.l.r.l.r.l.r.l.l.r.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.l.r.l.l.r.l (by decide +kernel) part_llllllrlrlrlrllrll part_llllllrlrlrlrllrlr

theorem part_llllllrlrlrlrllrrl : start.l.l.l.l.l.l.r.l.r.l.r.l.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1e36d438d9c6cc7360d9b936395a72e930e66d3606d9b10dc6adc71b26ccd41d96d23ae43596e8d36e0e6749b90e9078dcb939681acd6366b06d9b169b3635a6d09d2cd9b1acd611ab4da4d9c59b38d67083b3620
  decide +kernel
