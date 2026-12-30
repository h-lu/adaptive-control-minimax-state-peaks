module

public import PeakReview.Proofs.MixM4.Part0020

/-! Mixed root 4, leaves 410709 through 430435 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M4

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_llrllrlllr : start.l.l.r.l.l.r.l.l.l.r.ok := by
  apply Work.checked _ 0x6d36398d726d1ac2d96cd626b46ad66b44d721ab562d66b4535a35ad35a26b41365b1b32d46ccb5a636996d320e97272b51a6ba8ba92d693a9696c8dab536a16d16acd6b30ad6906b4d3355a9d32d940d6b549ad1ac6cb64b365896ad968d59b2d4339d136d45ad0d9a6b3616cd8d9689b52d6b11b361ab5a936360c6d32d5a4b5a66cc74ae94e968da9846cce4d96c8d593399a990
  decide +kernel

theorem part_llrllrlll : start.l.l.r.l.l.r.l.l.l.ok :=
  Work.join start.l.l.r.l.l.r.l.l.l (by decide +kernel) part_llrllrllll part_llrllrlllr

theorem part_llrllrllrllllll : start.l.l.r.l.l.r.l.l.r.l.l.l.l.l.l.ok := by
  apply Work.checked _ 0x1d4d6a8e6d5a0b9d44d69ad3351d1b1ad688d5ca72e4ec717a21ad6366b06aad56a8d5a99b8ae5305b6a36d683ac6d609b58b4da39a6359a6b361726b5a2d1ad2d93a68356a6b46ad3568d5a836355ac72b35359986c0d69ad0d6ab54d5a84
  decide +kernel

theorem part_llrllrllrlllllr : start.l.l.r.l.l.r.l.l.r.l.l.l.l.l.r.ok := by
  apply Work.checked _ 0x1ad4ea36cb1b50d6a746d4e83716e26d1d3931b36d18db83359d16ad5a273906ad4d5a8d69a6acd50399d31b3986b34d98d6a6d1ab53580d359b5626b46cd4e4e61e9968ea8d9b5469b34172b5358d668d6cd16d89cd1ab51b52b94d5a09b3358ea746cc2d69ab34d584399b1ce1b2d8d1b66c3a34d6cd8d6c27710da71a6da63a360d69b46ad4d6a1b3369d01b363658e99b1ae536a1ccd8d3a66c0731cce8d5969b2d0cd69d85ad356a26cba91b2d3586b3662d6b13a68d5a86d6c9d0ed3834e9723599acd585b35a89acb590366ad19ad335a3566a3a65d26e2d4d640d0dd85a6ec2d1b64b4db2586caf14d5ca35a59749ad2cb904
  decide +kernel

theorem part_llrllrllrlllll : start.l.l.r.l.l.r.l.l.r.l.l.l.l.l.ok :=
  Work.join start.l.l.r.l.l.r.l.l.r.l.l.l.l.l (by decide +kernel) part_llrllrllrllllll part_llrllrllrlllllr

theorem part_llrllrllrllllrl : start.l.l.r.l.l.r.l.l.r.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x6ccb94da973628d97474b6990d5a9ab51d535a82dce8ad1cad36e15ce8a1b5a3556ab54136cd85ab4d68e1ad368dc1cb94d69ad1c1ad364d5a9a86c6d5a3363998d66ac5c6d62d1ad6358e60d669ad35a0d836ea8d86b71c16cb936e13ce26d88d5a6e362ba711ce55ce20d5a9ad31d537146d68dc09b334e9a35a669ad0b5a95acd662e46b35a9b21ace62d8d9ac1aae56356a8d5ca9acd581b03566ce2d4d1b39560d9ad4d684
  decide +kernel

theorem part_llrllrllrllllrrl : start.l.l.r.l.l.r.l.l.r.l.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1b3635b0b9366c6b617235a9ad1b385a6ab535a39c6c2e4355ca732b9c51b4ccb6935a665b5882
  decide +kernel

theorem part_llrllrllrllllrrrl : start.l.l.r.l.l.r.l.l.r.l.l.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x6cba7135b2359b346cd6136731d86b535a83a56d389d2d16cd8d8b5a6c4d5a9ac6ce2274e2d65ac46b36359c5a9ac3669ab3609d2b4d4d69a5b3626b43a66b2d0d65b326cb59036cd8ec275a9d06cb64cd9ad1b36135a666ad4d680
  decide +kernel

theorem part_llrllrllrllllrrrrl : start.l.l.r.l.l.r.l.l.r.l.l.l.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1ce38d8e74761ac374f28dc9cd50d9d81b35a8d69ad0dc6c0e99c9ccd1ce39c371c1ace9b30db36368398d7334d987671b31ce0367386c6e6360d5a9ab51aad65355b3b0b06cd8d8da6b500e999cd4c76336666ac6b43474e8e37136666c9ac6d235a71ae3a1ad336672c46cb4d72365a6b581b3a6b30d66b1ad366c06ccb671397235a5ad26b436d46ad935a00
  decide +kernel

theorem part_llrllrllrllllrrrrrl : start.l.l.r.l.l.r.l.l.r.l.l.l.l.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1b3393671c8db26c749ad8e5a3ac6dc06b4da6c0e5a69ab530db38d879986b535836666c9b3366c6c1b3353666b341b86cd8d8e70d5a6cd8d9b0361b2da4d8d6396969ac0d6c71d26ccd98e71ce0e1b538d66cd861ccb536668d99b3318e669ab46d621b6731b61b630db363a34366ccd661b386ccd66cc606cd359a6b0d66ad836a743968d5b316d49cb435a6d1b3474e8d9b06ad8d666b06cd3a66c359accd81b35a38d9b186ccd698d96b0d6cc6d60da5b480
  decide +kernel

theorem part_llrllrllrllllrrrrrr : start.l.l.r.l.l.r.l.l.r.l.l.l.l.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x6cd9a7236ad8d6835ccec361d9cc6cd80da6d91b3b3035ca6b51ab671c6356cd8ec306cd8da6d03969b398ec1ad3569a7381ccec3670db1d0ea9ad34d9b21ce06cda371b0e6c39b46cd86ce835c9c6cc74e8d9c1ad36366359a5ad35807936b4e83669c9cd9b0db1d03b3387b306ad6c70d9726ce01ad8da2d9365b1ad919b235a6cc6cd16c9ad35a366b42d90d5a9aad946ce335a4d6e1b466cd880d6b4d8b1ad91ab6731b361b0d6b4ec306d93a398d6ccc6d41b398d9b0cdac6b3546359b473688d669d38da61acd3665b307536b0366c6d19ad35a366c6d839c1b2db1ab611b3a36639c3659ac738d8d873835a6d1b34e66b083745a6cb1b68b4da586ad4d5a8d6c7619c9ad8ec33900
  decide +kernel

theorem part_llrllrllrllllrrrrr : start.l.l.r.l.l.r.l.l.r.l.l.l.l.r.r.r.r.r.ok :=
  Work.join start.l.l.r.l.l.r.l.l.r.l.l.l.l.r.r.r.r.r (by decide +kernel) part_llrllrllrllllrrrrrl part_llrllrllrllllrrrrrr

theorem part_llrllrllrllllrrrr : start.l.l.r.l.l.r.l.l.r.l.l.l.l.r.r.r.r.ok :=
  Work.join start.l.l.r.l.l.r.l.l.r.l.l.l.l.r.r.r.r (by decide +kernel) part_llrllrllrllllrrrrl part_llrllrllrllllrrrrr

theorem part_llrllrllrllllrrr : start.l.l.r.l.l.r.l.l.r.l.l.l.l.r.r.r.ok :=
  Work.join start.l.l.r.l.l.r.l.l.r.l.l.l.l.r.r.r (by decide +kernel) part_llrllrllrllllrrrl part_llrllrllrllllrrrr

theorem part_llrllrllrllllrr : start.l.l.r.l.l.r.l.l.r.l.l.l.l.r.r.ok :=
  Work.join start.l.l.r.l.l.r.l.l.r.l.l.l.l.r.r (by decide +kernel) part_llrllrllrllllrrl part_llrllrllrllllrrr

theorem part_llrllrllrllllr : start.l.l.r.l.l.r.l.l.r.l.l.l.l.r.ok :=
  Work.join start.l.l.r.l.l.r.l.l.r.l.l.l.l.r (by decide +kernel) part_llrllrllrllllrl part_llrllrllrllllrr

theorem part_llrllrllrllll : start.l.l.r.l.l.r.l.l.r.l.l.l.l.ok :=
  Work.join start.l.l.r.l.l.r.l.l.r.l.l.l.l (by decide +kernel) part_llrllrllrlllll part_llrllrllrllllr

theorem part_llrllrllrlllrl : start.l.l.r.l.l.r.l.l.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x72b671c8ec8d9b386cd839e8756a3ab50356ccd1b4e1d9a8db1b40da9b1b4e1d33636a706ab69359a6b4e8359b361b35a6d01b36366c359b31ab36a700e671c9d2cd8d9c1b3634d66b1b3606b4d9b0d9ad075372d0e6d683b1b61d8e06cccd99b1b4e0d6c6d0ed46b6c1b636c072b6668d6cd836731b360d65ad36706ba4d686b4cd69ad0d699b36340d96ccd86d31b34d359b1ccd8366c6d8035a6b46cb4d9686cb4db168d969b2d03a65cad9c4d689b2e990db2e46d996cc86dab506d58dab08
  decide +kernel

theorem part_llrllrllrlllrrl : start.l.l.r.l.l.r.l.l.r.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1d96c8dccb66439ba0eab51b55a84
  decide +kernel

theorem part_llrllrllrlllrrrl : start.l.l.r.l.l.r.l.l.r.l.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1ab5368db26c5ad8db0c9d8ada9b510d9ab953ca0e70
  decide +kernel

theorem part_llrllrllrlllrrrrl : start.l.l.r.l.l.r.l.l.r.l.l.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1acd68d5a6cb4359b2d1ad365a0
  decide +kernel

theorem part_llrllrllrlllrrrrrl : start.l.l.r.l.l.r.l.l.r.l.l.l.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x6cd8d9b0db0e71b43999b30d9d386cd86cd8dc0dd1b8756a3c3b1c0d9b1ce1b636d06cd8d70e6c6e06cd8d8d66b46cd81b398d6c366c6d81d9723b2d90e7683ac761d8f00d96c9b36368738e39ad0d686cad5359ad8d5a86cd83999b35a1ad81b62d9b18d69b4366c6c6b4d686cd8cdb183997272e86cb64e6c1b36a74366c1ad38d69ad0d699ad8e00
  decide +kernel

theorem part_llrllrllrlllrrrrrr : start.l.l.r.l.l.r.l.l.r.l.l.l.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x6ad36363a70db1d360db1cc6d8d8738d99d340e66b94e86cd83569ab46ad4d5a86b58cd69ad039ec473c1cf503a59a738d98e6781aea4d9b06ad35a3569ad0d66b19ad35a06f2e43ab1d83ab51d5a80d65b4d89ad66c46cd9b13acd681b63670d8da6d906ad4d5a8d6a6b50d69ad1b4da81b36392dcc64dac6d8e1cd86b363563a4e60d9cd85b1b9368da5b30355aa732d399686ad4d69ab501b6938ec98d726d1b64e0d9b1b4d86b4d68d9b039c5729acd68cd8da1d2d93635a6c5cc72d06ab54d5a6ad0d5a9ab5356a00
  decide +kernel

theorem part_llrllrllrlllrrrrr : start.l.l.r.l.l.r.l.l.r.l.l.l.r.r.r.r.r.ok :=
  Work.join start.l.l.r.l.l.r.l.l.r.l.l.l.r.r.r.r.r (by decide +kernel) part_llrllrllrlllrrrrrl part_llrllrllrlllrrrrrr

theorem part_llrllrllrlllrrrr : start.l.l.r.l.l.r.l.l.r.l.l.l.r.r.r.r.ok :=
  Work.join start.l.l.r.l.l.r.l.l.r.l.l.l.r.r.r.r (by decide +kernel) part_llrllrllrlllrrrrl part_llrllrllrlllrrrrr

theorem part_llrllrllrlllrrr : start.l.l.r.l.l.r.l.l.r.l.l.l.r.r.r.ok :=
  Work.join start.l.l.r.l.l.r.l.l.r.l.l.l.r.r.r (by decide +kernel) part_llrllrllrlllrrrl part_llrllrllrlllrrrr

theorem part_llrllrllrlllrr : start.l.l.r.l.l.r.l.l.r.l.l.l.r.r.ok :=
  Work.join start.l.l.r.l.l.r.l.l.r.l.l.l.r.r (by decide +kernel) part_llrllrllrlllrrl part_llrllrllrlllrrr

theorem part_llrllrllrlllr : start.l.l.r.l.l.r.l.l.r.l.l.l.r.ok :=
  Work.join start.l.l.r.l.l.r.l.l.r.l.l.l.r (by decide +kernel) part_llrllrllrlllrl part_llrllrllrlllrr

theorem part_llrllrllrlll : start.l.l.r.l.l.r.l.l.r.l.l.l.ok :=
  Work.join start.l.l.r.l.l.r.l.l.r.l.l.l (by decide +kernel) part_llrllrllrllll part_llrllrllrlllr

theorem part_llrllrllrllrll : start.l.l.r.l.l.r.l.l.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x6b34d59a9b30b69ab44da972356b345b526b4356a6ad1ab53586ad94d6a36574a6ad41acd399a5ad30e1ab34da66b4c359accd416b34d63a56a6ad1ab4d60b569acb51356acd17520dad2d5a0d5a9ab1e8cb4b56ad16a6a18
  decide +kernel

theorem part_llrllrllrllrlrl : start.l.l.r.l.l.r.l.l.r.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1d63ad0dc2e7464b669cb4cd6196a6b562d435ce2b472b4f1b15ce8a1b58d5ab505d4ead0dd09a6b568d4da39c6359ab169b58b46b53539a0d66b4d82f193669ad3361c5a838
  decide +kernel

theorem part_llrllrllrllrlrrl : start.l.l.r.l.l.r.l.l.r.l.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x6ab54d56a8db1672c5b62b4e95a0
  decide +kernel

theorem part_llrllrllrllrlrrrll : start.l.l.r.l.l.r.l.l.r.l.l.r.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x6cd8b9698da6b8c5ad8b4e5a0db0d996b31b4d8b66918d669ccd2d69866acd65b08d6669ad35a3619b33599b09ab668b6b10dc9b1ace361d38e85b2e4d96c872e4da366c35969cb51b342da4738b969c39c5cf08d9ab43669b31ad4d8d9b05c1b2d3968d98db196cda0d6c35a6b1b1b2d9a18d699a6b8cd8b6986d1acd3665b082d9a6b2d86cd5a26d4da1b58da8d86cd3635a6c6c2d99b31b13669b32d86b35688d99ad1ab526d636a06ad4d68d56a9ad04dab45d26d8d1ad8d3986cb4d973238d5a6ccb518d59aad46d48d5b33466d626b63416ad4d8d668dab46d26d1a9d2e4d608
  decide +kernel

theorem part_llrllrllrllrlrrrlrl : start.l.l.r.l.l.r.l.l.r.l.l.r.l.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x6ad8d6a33569b2d91365b52359b3619ad689b358e43659b36366c2d1ab59d161b2d8db234d96c732e6463a719ab56a20cdac5b26d1cd31acd399b30b6d1936ad1b23566cb51ad689cd06b358d5a9ab504
  decide +kernel

theorem part_llrllrllrllrlrrrlrrl : start.l.l.r.l.l.r.l.l.r.l.l.r.l.r.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x6b4d8d98da5ca6b46b4d83366ab46c4d9a6ccb58736c23666c6cd2d986cd356b09b58dab0366b61e1ad1b4b935a1b3a3636b4786b41ce1ab535a72d0d9b1b35a09ad36366369d1ad360ceab46d8472d398d68e5b272d1b434d59b3386cd84d99a72d3635986cd356b083566ac72cd61b62b4e568db15a6cad02
  decide +kernel

theorem part_llrllrllrllrlrrrlrrr : start.l.l.r.l.l.r.l.l.r.l.l.r.l.r.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x733a70d9cc3a4db1c69cb9358764e8d8d6d871b06366c6cd86ccd63a71b308da9b46d86d38e0d6a6e46cb6936874e2d69b641ab535a359ac366c71972b535a07334e99d30d669b32d6606cd6a38d9b18366c6b45d3363a71b0d9b1ccd83a46d38e674e1b39861ccb671395b3886cba74365b2356b626b91cb936873a3635a6ce21d3836731ad86d36399a3a9c6d3608d5b26d46cd686d93a366b00e70
  decide +kernel

theorem part_llrllrllrllrlrrrlrr : start.l.l.r.l.l.r.l.l.r.l.l.r.l.r.r.r.l.r.r.ok :=
  Work.join start.l.l.r.l.l.r.l.l.r.l.l.r.l.r.r.r.l.r.r (by decide +kernel) part_llrllrllrllrlrrrlrrl part_llrllrllrllrlrrrlrrr

theorem part_llrllrllrllrlrrrlr : start.l.l.r.l.l.r.l.l.r.l.l.r.l.r.r.r.l.r.ok :=
  Work.join start.l.l.r.l.l.r.l.l.r.l.l.r.l.r.r.r.l.r (by decide +kernel) part_llrllrllrllrlrrrlrl part_llrllrllrllrlrrrlrr

theorem part_llrllrllrllrlrrrl : start.l.l.r.l.l.r.l.l.r.l.l.r.l.r.r.r.l.ok :=
  Work.join start.l.l.r.l.l.r.l.l.r.l.l.r.l.r.r.r.l (by decide +kernel) part_llrllrllrllrlrrrll part_llrllrllrllrlrrrlr

theorem part_llrllrllrllrlrrrr : start.l.l.r.l.l.r.l.l.r.l.l.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x6cb4d9a5ac8b569acb644d6ad16d48d66b345ad689d2e4369c5ad31d38b69c46cd36636996b3609ad366c3566b2d41b35a336b461ad34d98da6c5ad35833596c6cd2d6984d66b2d16b56882d6ad1b89b4738c6b34d5b30b74536ac6c8d66cb46b589ce06b4d5a6b413969b1ccd1ad5a2e94e5a3a5c9cc16b2d98d6996b2236b1749b6345ad8b539686b34d996b30cd59acb5136b1748b56cd16d589ad8d11b32d668dab1b49b19ce3226b33636c69a5cb4c35a6ccd610
  decide +kernel

theorem part_llrllrllrllrlrrr : start.l.l.r.l.l.r.l.l.r.l.l.r.l.r.r.r.ok :=
  Work.join start.l.l.r.l.l.r.l.l.r.l.l.r.l.r.r.r (by decide +kernel) part_llrllrllrllrlrrrl part_llrllrllrllrlrrrr

theorem part_llrllrllrllrlrr : start.l.l.r.l.l.r.l.l.r.l.l.r.l.r.r.ok :=
  Work.join start.l.l.r.l.l.r.l.l.r.l.l.r.l.r.r (by decide +kernel) part_llrllrllrllrlrrl part_llrllrllrllrlrrr

theorem part_llrllrllrllrlr : start.l.l.r.l.l.r.l.l.r.l.l.r.l.r.ok :=
  Work.join start.l.l.r.l.l.r.l.l.r.l.l.r.l.r (by decide +kernel) part_llrllrllrllrlrl part_llrllrllrllrlrr

theorem part_llrllrllrllrl : start.l.l.r.l.l.r.l.l.r.l.l.r.l.ok :=
  Work.join start.l.l.r.l.l.r.l.l.r.l.l.r.l (by decide +kernel) part_llrllrllrllrll part_llrllrllrllrlr

theorem part_llrllrllrllrrl : start.l.l.r.l.l.r.l.l.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1ace369c35a6d1ad4da0e71c3669b361cf03669ac6d4d8d6686ad3596a1ad68dac0e66731b334e6686b63687a8e743c7641b34d9b0e4ea75186b5368d6a6c35a9b46b53683566a6ad2e5a686b66b0366c6cd86b34d59ab00d69b1ab5356a0d6a6b50e765a1e18
  decide +kernel

theorem part_llrllrllrllrrrl : start.l.l.r.l.l.r.l.l.r.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1d96c8ecb643b1d838
  decide +kernel

theorem part_llrllrllrllrrrrl : start.l.l.r.l.l.r.l.l.r.l.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1ab52d5a9356b16e8b374588
  decide +kernel

theorem part_llrllrllrllrrrrrl : start.l.l.r.l.l.r.l.l.r.l.l.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x6b53a8f13998d65acd26cb59a46d4da89ad35a3a740e97326c6cb9935b236a6d44da7474e80
  decide +kernel

theorem part_llrllrllrllrrrrrrl : start.l.l.r.l.l.r.l.l.r.l.l.r.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1b363638db18d8d5b3467638c6d6d10ea731c6b368e1b1b34da3c738369b4d8360d5a9ab46ad4d5a86ad4d5a356a6ad40f1ce1ce0da71d9272e4da36d89c1ad358d9b0d66b1ad35a078e70e70356b45ab98d5ac391b65b1b2d906b4d68da71b53a1ccba740ecd366c06b362d5ad1b31366cd8db08d69ac73398d5b0e46d96c6cb6406b535a3b196b63b09d32da744356a6ad46ae64d6a079c39c2dc64d5a6cc6b635a6b41b4da1c6b34d96b4c30dce1c973c349ab5c366d86cc366c760ec36731b39874e1cc0dc56ca6d8b4d961aab54d6c6d9169ad3a8b406b69b13b0d8d96cd366c31adc435b362746c6d5a6b50ec39c0f15a6b5a338738ae53669b3619a6e341ab53568d56a72cd600
  decide +kernel

theorem part_llrllrllrllrrrrrrr : start.l.l.r.l.l.r.l.l.r.l.l.r.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x6ad68b4da359ad1d8ec8766d03669b617272d1ab668cec718dad35a80d69ac6cb4d5a1acd635a6b40e71ce0d69c6c6cb5ac4d686b4e8d8d736271b078e70366c6cd86b3358d69c6b306d6cd06ad9a359b3360f41b36365b0d69ad4e86ccb96c0dc6cd8d96c0d9cc6cd86b4d8d98d69d1ab4d606d66cd806cb3658db166cb0d69ad1b63a2d39c5a06b4d6cd19a365a9ab36355a9acc38d6b460d69ad1ab5356a06cb6935a3969cc365acd689ad91b38b5ac4d683569ad39986d80
  decide +kernel

theorem part_llrllrllrllrrrrrr : start.l.l.r.l.l.r.l.l.r.l.l.r.r.r.r.r.r.ok :=
  Work.join start.l.l.r.l.l.r.l.l.r.l.l.r.r.r.r.r.r (by decide +kernel) part_llrllrllrllrrrrrrl part_llrllrllrllrrrrrrr

theorem part_llrllrllrllrrrrr : start.l.l.r.l.l.r.l.l.r.l.l.r.r.r.r.r.ok :=
  Work.join start.l.l.r.l.l.r.l.l.r.l.l.r.r.r.r.r (by decide +kernel) part_llrllrllrllrrrrrl part_llrllrllrllrrrrrr

theorem part_llrllrllrllrrrr : start.l.l.r.l.l.r.l.l.r.l.l.r.r.r.r.ok :=
  Work.join start.l.l.r.l.l.r.l.l.r.l.l.r.r.r.r (by decide +kernel) part_llrllrllrllrrrrl part_llrllrllrllrrrrr

theorem part_llrllrllrllrrr : start.l.l.r.l.l.r.l.l.r.l.l.r.r.r.ok :=
  Work.join start.l.l.r.l.l.r.l.l.r.l.l.r.r.r (by decide +kernel) part_llrllrllrllrrrl part_llrllrllrllrrrr

theorem part_llrllrllrllrr : start.l.l.r.l.l.r.l.l.r.l.l.r.r.ok :=
  Work.join start.l.l.r.l.l.r.l.l.r.l.l.r.r (by decide +kernel) part_llrllrllrllrrl part_llrllrllrllrrr

theorem part_llrllrllrllr : start.l.l.r.l.l.r.l.l.r.l.l.r.ok :=
  Work.join start.l.l.r.l.l.r.l.l.r.l.l.r (by decide +kernel) part_llrllrllrllrl part_llrllrllrllrr

theorem part_llrllrllrll : start.l.l.r.l.l.r.l.l.r.l.l.ok :=
  Work.join start.l.l.r.l.l.r.l.l.r.l.l (by decide +kernel) part_llrllrllrlll part_llrllrllrllr

theorem part_llrllrllrlr : start.l.l.r.l.l.r.l.l.r.l.r.ok := by
  apply Work.checked _ 0x1f7c1707b9416eb08
  decide +kernel

theorem part_llrllrllrl : start.l.l.r.l.l.r.l.l.r.l.ok :=
  Work.join start.l.l.r.l.l.r.l.l.r.l (by decide +kernel) part_llrllrllrll part_llrllrllrlr

theorem part_llrllrllrrlll : start.l.l.r.l.l.r.l.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1ab359b1ad31b36390cd56b4d68d65a18d5aa6b4d6865ab359ac323569aa5369b46cb646c935ab58d61b5a1b1ad5a33b18d86ab4c9b30
  decide +kernel

theorem part_llrllrllrrllr : start.l.l.r.l.l.r.l.l.r.r.l.l.r.ok := by
  apply Work.checked _ 0x6b332d9b1b1b339136596ccd4db1a23565b2c8d696a935a6b471ad22d69b272d35a1ace4d69b21ce2d66d1365b2365ad1cb641b362d9935b16b62365b26ccb5a1b2d365b2066b3636635a6d1a369b172e1ccb991b3635a6b40d5a6c6ccb61cb36399b0d96b46b360346cd8d8d6a66d30d726b1acd68da0b56a6b4cd6986acd69ae1ac11ad35a35a6b43569aad46ad356a08d965ab63589ab666cc46b61aad26ab54d6896cb58d9a8b65b26b3644d9a6cd85acd8d9b08d68d9a6b16cb5365a8c6d2d69b3446b4366c5ad3626b4cb5a6c46b4e5a1aad6a6c4d56b4d235a6b408
  decide +kernel

theorem part_llrllrllrrll : start.l.l.r.l.l.r.l.l.r.r.l.l.ok :=
  Work.join start.l.l.r.l.l.r.l.l.r.r.l.l (by decide +kernel) part_llrllrllrrlll part_llrllrllrrllr

theorem part_llrllrllrrlrll : start.l.l.r.l.l.r.l.l.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1e62ba4d5a6995aaca3594e5a753a1ab4d686ab535a8e56a6cad415b36356c3669ab4d6829ad35a3598e9726ad0d66c6ab535a82b572d351ad6851ab5354d5a9d2b946cad66a0d6b4e98d96b40d8b569ab466e2b54d95a8e96729acad4166b4d4cd5a6c6ad4d5a0a0
  decide +kernel

theorem part_llrllrllrrlrlrll : start.l.l.r.l.l.r.l.l.r.r.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1aad5355aa369b45ad2d690
  decide +kernel

theorem part_llrllrllrrlrlrlrl : start.l.l.r.l.l.r.l.l.r.r.l.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1ad35c3596c35b4d89b51ad9cc6d84dab5a3a06d2e4da9d0738daa6d4366c0cd9b1b274ce98dd8c9c6d50e59b1d33606366c75a333a6619b3632e5a6b1b3639684eb16cd98d66e08e5726ad0e71732e46ccb646cb693596c86d4c732d4d96a365a9b2d90e43b66c317b14794f287963635a62d64ec6d86b3616b205b365b0ce95acd9b09a9aae946ad535ab50cea5c87b14e8f298ec6a6cd169ad4b408
  decide +kernel

theorem part_llrllrllrrlrlrlrr : start.l.l.r.l.l.r.l.l.r.r.l.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x75336a35ad35a3ad0c6da9c43a669d33a0b66c6b616b4d6365cb426d4e359acd11ab51ccd6399ce0b669acd84d3566cb51ab56a18732d96b46b5135ad8da2369d0d9cc6d85cb4d6c36672d09ad4e3669b39846ad356813a71b53b0733985ab692d5a8da9726b0d74c99ad51cad6cd134d5728235a999ccb539973226ce355b2d446ad662d56cb4d1366c7486d6c658f4ac3672e4e5365ad069b2d56cb4416b2d4d9a5b32359b344cd6ad174a355acb516b5689d2e439c7331cce705b63663966d8272c6cb5365cc8d66cd61351b32d4d9b16cc8d65a9b62d990d3566ccb516b56a209cb66b0d750b6a6d1b13a9e45b366b0d9b508e5a731b346b5a2ba5395a8ea5c9b4c10
  decide +kernel

theorem part_llrllrllrrlrlrlr : start.l.l.r.l.l.r.l.l.r.r.l.r.l.r.l.r.ok :=
  Work.join start.l.l.r.l.l.r.l.l.r.r.l.r.l.r.l.r (by decide +kernel) part_llrllrllrrlrlrlrl part_llrllrllrrlrlrlrr

theorem part_llrllrllrrlrlrl : start.l.l.r.l.l.r.l.l.r.r.l.r.l.r.l.ok :=
  Work.join start.l.l.r.l.l.r.l.l.r.r.l.r.l.r.l (by decide +kernel) part_llrllrllrrlrlrll part_llrllrllrrlrlrlr

theorem part_llrllrllrrlrlrr : start.l.l.r.l.l.r.l.l.r.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x6b5a6b1ad0b6b6344d68d9a6cad94656ad4d5a328d5a54
  decide +kernel

theorem part_llrllrllrrlrlr : start.l.l.r.l.l.r.l.l.r.r.l.r.l.r.ok :=
  Work.join start.l.l.r.l.l.r.l.l.r.r.l.r.l.r (by decide +kernel) part_llrllrllrrlrlrl part_llrllrllrrlrlrr

theorem part_llrllrllrrlrl : start.l.l.r.l.l.r.l.l.r.r.l.r.l.ok :=
  Work.join start.l.l.r.l.l.r.l.l.r.r.l.r.l (by decide +kernel) part_llrllrllrrlrll part_llrllrllrrlrlr

theorem part_llrllrllrrlrrl : start.l.l.r.l.l.r.l.l.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1ad4b669b36135b5235ad26d0d5aa5b2d8e65b226cb56cb446d8b90ce66c6d3361b2d9c3656c86cd6366c6cd81b1b36366c3671b4d86cb69c0da6c6cd8d9b031b3363671cc3365b274cb6468d66cd16cd8d9b08d8d9b1b2d86cb670d95b21b4d9b1b3606c1ad3a0
  decide +kernel

theorem part_llrllrllrrlrrrl : start.l.l.r.l.l.r.l.l.r.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x6ad94da8d69b435b2746c6b53682d96d3626d91b35a6b44ec1b4b6c64d6d2365b4d89b641ad366c35a6cd818d99cc6ce36616b53635a9b0d699b1ad4d82369b1b4e1b536369c16cb66c6b613732398d69c5b2e98d96c8c6ad5b1ab644365b4d89b646c6ad9b1b61373239c0c7336399b0b5aa6d46b9c4da1b535a36a9b410d6c9b46c6d38d86b5935a35a369d1b06cd8d6b18e6b60d365b3626d90d9c72c6b6705b4d98db430d5a9b361ad4d9ac06b4da3670da6c5acda0d6c9c6c6d3361b6362d8d69c6c06c6d4d8e70e99b1ce0b5b3626d1b664e1ae64d6c8d6c9d06b36366c3673818e66c733616d4d8da6c3699b1b5360835a6b45ab94d5ca1ad35a2d69ad10
  decide +kernel

theorem part_llrllrllrrlrrrr : start.l.l.r.l.l.r.l.l.r.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x73363a66c3a65b386d33364356cc7336369c73036359ccd8d96c1b669b341b0e669aa5cccd9369c6c6c8d1ab64b671b1b3639846cd86b668dad0d83a4
  decide +kernel

theorem part_llrllrllrrlrrr : start.l.l.r.l.l.r.l.l.r.r.l.r.r.r.ok :=
  Work.join start.l.l.r.l.l.r.l.l.r.r.l.r.r.r (by decide +kernel) part_llrllrllrrlrrrl part_llrllrllrrlrrrr

theorem part_llrllrllrrlrr : start.l.l.r.l.l.r.l.l.r.r.l.r.r.ok :=
  Work.join start.l.l.r.l.l.r.l.l.r.r.l.r.r (by decide +kernel) part_llrllrllrrlrrl part_llrllrllrrlrrr

theorem part_llrllrllrrlr : start.l.l.r.l.l.r.l.l.r.r.l.r.ok :=
  Work.join start.l.l.r.l.l.r.l.l.r.r.l.r (by decide +kernel) part_llrllrllrrlrl part_llrllrllrrlrr

theorem part_llrllrllrrl : start.l.l.r.l.l.r.l.l.r.r.l.ok :=
  Work.join start.l.l.r.l.l.r.l.l.r.r.l (by decide +kernel) part_llrllrllrrll part_llrllrllrrlr

theorem part_llrllrllrrr : start.l.l.r.l.l.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x7a4e75a6c85ea272e4d8cd5b135a65ad3921acd99c8d9b19e31cb663666c0f436ad99a18f3398db06db1c6cd86cdc0739741ab568da6c6cc6ce3366c0dab99a03b35a16d6c275a742eb4d611b36635b0e366c6d86359ad0d99b31ad335a61da1b3366c3599ad360e1ab4d69ad880751b56b197688de6266cd3666c366c731b336369c0d69acd61b359ac0e9ab668e70356cd35a1acd99b0ed06ead00d0
  decide +kernel

theorem part_llrllrllrr : start.l.l.r.l.l.r.l.l.r.r.ok :=
  Work.join start.l.l.r.l.l.r.l.l.r.r (by decide +kernel) part_llrllrllrrl part_llrllrllrrr

theorem part_llrllrllr : start.l.l.r.l.l.r.l.l.r.ok :=
  Work.join start.l.l.r.l.l.r.l.l.r (by decide +kernel) part_llrllrllrl part_llrllrllrr

theorem part_llrllrll : start.l.l.r.l.l.r.l.l.ok :=
  Work.join start.l.l.r.l.l.r.l.l (by decide +kernel) part_llrllrlll part_llrllrllr
