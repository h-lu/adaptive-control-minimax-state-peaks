module

public import PeakReview.Proofs.MixM1.Part0025

/-! Mixed root 1, leaves 509719 through 529544 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M1

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_llrlrlrlrlrllllrl : start.l.l.r.l.r.l.r.l.r.l.r.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x736a3c2dba86c6b43729b6711ab5a4e5d21b9936c9ab5a416d5a36cec28ea636c6e5686d4f283a0e9a7316b649b2e64b0dcb61cdac8f0b6c6d946c6b41cad693671a6d316ad920d96c8d9b166ea519b335ad28d136cd89b2d6c46cc6d9c4db36239749b05ad695d28b66ce2b5a5189cba4d8d8d96b6272d691b0b5e95246ad92b46e64db362356b49cb5a437326d9c4d5ad882d9ccb4d9c51e54739968d6cae5074356cd89b2d6c46cc6d9b1356cd88e5ad26c16b5a574a3366cd8ad69462365b33169ab64a1ad91acb66b4a92356ac95d28
  decide +kernel

theorem part_llrlrlrlrlrllllrr : start.l.l.r.l.r.l.r.l.r.l.r.l.l.l.l.r.r.ok := by
  apply Work.checked _ 0x1b669cd84d96cb648e636d8e26d9a73611aea4e0b6b4a7516dc536b4a344e5d26c6c6cb5a4e5d23616af4a648d6a568da9b6c7611b5a4e5d486e536a6ad96905b5636b8a398db568753a83a1b66c4d96b48e636ce26d9b11cba4d82dab4a7a516d714dab928d11b2d92b56c943a8d59732b49365b3345d26ad929a72e93636365ad272e91b0b5e9524d96ccd1748d616b48d58
  decide +kernel

theorem part_llrlrlrlrlrllllr : start.l.l.r.l.r.l.r.l.r.l.r.l.l.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.l.l.l.l.r (by decide +kernel) part_llrlrlrlrlrllllrl part_llrlrlrlrlrllllrr

theorem part_llrlrlrlrlrllll : start.l.l.r.l.r.l.r.l.r.l.r.l.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.l.l.l.l (by decide +kernel) part_llrlrlrlrlrlllll part_llrlrlrlrlrllllr

theorem part_llrlrlrlrlrlllr : start.l.l.r.l.r.l.r.l.r.l.r.l.l.l.r.ok := by
  apply Work.checked _ 0x1cb4ba934d972d26c2d9752c93639c5ac6d16cb92ea4d39c5b2e49b09ac3968
  decide +kernel

theorem part_llrlrlrlrlrlll : start.l.l.r.l.r.l.r.l.r.l.r.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.l.l.l (by decide +kernel) part_llrlrlrlrlrllll part_llrlrlrlrlrlllr

theorem part_llrlrlrlrlrllr : start.l.l.r.l.r.l.r.l.r.l.r.l.l.r.ok := by
  apply Work.checked _ 0x1b2d8d8b5395a2dcb472b5a47a86b1b34b9a49cda8ad66ad473586b436a6d9c46d6935d21b536ad6905ae358d58d66b86ad430e5cc5d49b2d928e6d4578b6359a9cd61ad072b5a4e9a7317520d96c8d95a96b35b14c46ad4ea29bc5b0e56b48f50e5a36999ccc6355aa51ad0
  decide +kernel

theorem part_llrlrlrlrlrll : start.l.l.r.l.r.l.r.l.r.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.l.l (by decide +kernel) part_llrlrlrlrlrlll part_llrlrlrlrlrllr

theorem part_llrlrlrlrlrlrlll : start.l.l.r.l.r.l.r.l.r.l.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1cd8dc2d69365b345d23a56371c746cd89b8d8e6c2d6c46b2cea50b65ab24d6a5699b2e668b4d6a5345d23a5635ab646cd89cdc370ea366c46cb5a4e5c968765a366c63c71b2d986cd8c36cd89acb5a41d1b2b3634d6c6b651ab09ccd8d9cc2d94d99b345a3a958d9b1cd8746ca6cd8d9b0b5a51b2e4b4ea50b56b3a54c46cb64aea50
  decide +kernel

theorem part_llrlrlrlrlrlrllrllll : start.l.l.r.l.r.l.r.l.r.l.r.l.r.l.l.r.l.l.l.l.ok := by
  apply Work.checked _ 0x1ce3c3970d9b46ac6d706b50da9b591b1cdcc8da61ab646d95ca335ad51d08d96cd8d86d986cd86ad536a3a1b3638d5a9cca6cd0d9b19b35636c0d5ac35a56b4b44365a5d27529ccb3594d68d395a6c6ab50cd3a5596cae94d4943a6ce35a1ce9b439b43666c36c751ba1ad06ce366c3671ad0d96cd8d86d986cd86ad536a3a06b2d5a4d96c5d2366c6ad1b5a1ad1ad272b4d94d68d395a6c6acd433a40d6a96b35a56a30
  decide +kernel

theorem part_llrlrlrlrlrlrllrlllr : start.l.l.r.l.r.l.r.l.r.l.r.l.r.l.l.r.l.l.l.r.ok := by
  apply Work.checked _ 0x1b9c3c398e5b639c1b986b360dc7386ce7073639c1ce3636a6e711b360e71c6cda8d9b0365c9cb40e6c6e64dce21d8d9b9906c6d4dce2366c3726732d939c5c83729b1b64dc8d9ccb640d9b06cdcc8db3626d9b10d9b51b9c4db3620d636b49ba46cd96c86cd9b15ad286e7136b48d9b0d9ce2e4d9b141ad603969b38d9b06e70f0d9c3973636c1ae61ad3607363c2e6c6d9361b9b06cd839b1b9937388738da9b9c41b1b94db388d9b0dc99ccb64e71720db991b361b64d748d9ccb640d9b00d96cd89cb9335b11b346cb66c6b43596cd88dad26c0
  decide +kernel

theorem part_llrlrlrlrlrlrllrlll : start.l.l.r.l.r.l.r.l.r.l.r.l.r.l.l.r.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.l.r.l.l.r.l.l.l (by decide +kernel) part_llrlrlrlrlrlrllrllll part_llrlrlrlrlrlrllrlllr

theorem part_llrlrlrlrlrlrllrllr : start.l.l.r.l.r.l.r.l.r.l.r.l.r.l.l.r.l.l.r.ok := by
  apply Work.checked _ 0x1d3671b38d9b036cb66c1cd8f0b7361cd8db26c1b73606cd80f646d9c6d8d80db3635a1b66c741d936b486d6b0db3635a0e75903674e874d9c6b43671b6361b38d681ad364d5a8d666ad26d98d69ad0dad0d5b235690733d1e4e83666d5365ac6a81acd6ad928d8d9b1b35946ac0
  decide +kernel

theorem part_llrlrlrlrlrlrllrll : start.l.l.r.l.r.l.r.l.r.l.r.l.r.l.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.l.r.l.l.r.l.l (by decide +kernel) part_llrlrlrlrlrlrllrlll part_llrlrlrlrlrlrllrllr

theorem part_llrlrlrlrlrlrllrlrll : start.l.l.r.l.r.l.r.l.r.l.r.l.r.l.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x79a70dce3c390f31e1b4e71399c86f0f0e4dc6d86d3686d8e6d076c3b00d6cc6ce3669ac6e60739b0dc39c6c6e37039b1b366c1ccdb06da3366c7407638d99b0ec66ce0db361d9b06b63936686d9b0ecd83696d00f271da70dcf0f0e41e2e71c3b386da363671b03ce1d8e3670798ec66ce00e669ac6ce358dcc3a8738d8e71b835a8dad19b68e11e38e66c3663b1e1ab646e21b2d6a4d725366c5d26b6286b63671b2d839c731cb91d38d8d683b38761ce399b0d7036cb626b2d691b3635a35c4d9b17480
  decide +kernel

theorem part_llrlrlrlrlrlrllrlrlr : start.l.l.r.l.r.l.r.l.r.l.r.l.r.l.l.r.l.r.l.r.ok := by
  apply Work.checked _ 0x7a79c0de3c39c69cc1b9ce46e706d371366c80e6ece0de3c3669b00e9b3636c35a6b07c7839c726e391ce38e71c21ae71b0d66c6cd83c71b8d8dc6c1cb396341b9c6cd83ce1b8d3639c71ce310f31b36366c1ccd9b1ce0d66b180
  decide +kernel

theorem part_llrlrlrlrlrlrllrlrl : start.l.l.r.l.r.l.r.l.r.l.r.l.r.l.l.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.l.r.l.l.r.l.r.l (by decide +kernel) part_llrlrlrlrlrlrllrlrll part_llrlrlrlrlrlrllrlrlr

theorem part_llrlrlrlrlrlrllrlrr : start.l.l.r.l.r.l.r.l.r.l.r.l.r.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x779c0b76706e71b3606d99b360ec6cd8d9b01bb3836ce3671b3600f271ccf670798e81c6d4eb18d6c6ce365b0798c366ac6b65a4db1c746c8399bb30d86cd8dac6b6300
  decide +kernel

theorem part_llrlrlrlrlrlrllrlr : start.l.l.r.l.r.l.r.l.r.l.r.l.r.l.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.l.r.l.l.r.l.r (by decide +kernel) part_llrlrlrlrlrlrllrlrl part_llrlrlrlrlrlrllrlrr

theorem part_llrlrlrlrlrlrllrl : start.l.l.r.l.r.l.r.l.r.l.r.l.r.l.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.l.r.l.l.r.l (by decide +kernel) part_llrlrlrlrlrlrllrll part_llrlrlrlrlrlrllrlr

theorem part_llrlrlrlrlrlrllrrlll : start.l.l.r.l.r.l.r.l.r.l.r.l.r.l.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1b3372668b56ac9365b25d2366ad1b46b2b5351b363639c56b29ad06b51ad549b2b653533566ca6b46aa28d9d2a36a6e46c6da8d86b46aea3359d51a27334db26d1b0b5e5491b3636365a9ce29b34366c66cd5a8d6c0d5ac35a56cac4d9b1b46b2b4d46cd8d8e715b29ad06b51ad54874ace9565acae94d495d2835a8
  decide +kernel

theorem part_llrlrlrlrlrlrllrrllrl : start.l.l.r.l.r.l.r.l.r.l.r.l.r.l.l.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1b2e4ba4d5b2534d696b626cb64ba46b0
  decide +kernel

theorem part_llrlrlrlrlrlrllrrllrrl : start.l.l.r.l.r.l.r.l.r.l.r.l.r.l.l.r.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x6e39c3673839c6c39c6c6cdce2366c1ce38e6d46cd81cb4e5a0e71b361ce39b06e370d9b81b36a366c36e26d691b360e6c6d1b9c4dae2366c0d96a6e2d90366e646d9b136cd886cd8dce26d9b106c6d693748d9ab50d9b362b5a50db89b5a46cd86ce71726ce2835a1b9c4db362365ad26ba437326e711b66c4d96b483968d9ce2e4d7147546d33996c9ce2e435ad2b50740
  decide +kernel

theorem part_llrlrlrlrlrlrllrrllrrr : start.l.l.r.l.r.l.r.l.r.l.r.l.r.l.l.r.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x1ce366c39c7360d9b87360d9b51ad86dc4dad2366c1cd8d8dcc9b5c46cd81b2d365c839c6d4dce21ce366d41ce39c39c7381b9936e2366c399ab399436a6e711b361b5a4e366c0d59b2c0dce26d9c46ad6c4d7486e64dce236cd89ab5a41ad1b39c5c9b8a3d2a3699b2d939c5c86b5a56a0e86d9b136b48e636ce26d9b11ae938365b235ad2b19b35c56b4a310
  decide +kernel

theorem part_llrlrlrlrlrlrllrrllrr : start.l.l.r.l.r.l.r.l.r.l.r.l.r.l.l.r.r.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.l.r.l.l.r.r.l.l.r.r (by decide +kernel) part_llrlrlrlrlrlrllrrllrrl part_llrlrlrlrlrlrllrrllrrr

theorem part_llrlrlrlrlrlrllrrllr : start.l.l.r.l.r.l.r.l.r.l.r.l.r.l.l.r.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.l.r.l.l.r.r.l.l.r (by decide +kernel) part_llrlrlrlrlrlrllrrllrl part_llrlrlrlrlrlrllrrllrr

theorem part_llrlrlrlrlrlrllrrll : start.l.l.r.l.r.l.r.l.r.l.r.l.r.l.l.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.l.r.l.l.r.r.l.l (by decide +kernel) part_llrlrlrlrlrlrllrrlll part_llrlrlrlrlrlrllrrllr

theorem part_llrlrlrlrlrlrllrrlrl : start.l.l.r.l.r.l.r.l.r.l.r.l.r.l.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1b636c6ad0e6d8366cd86d8399a78d86ce0d9ac6b1b35a8751b36358d9ad0e836a6d91b1b6a3986b91aba8cd6754689b2d98d9a732b435b26ccd9a0d96cc35696b534436666d35a361ab52d9a9aa19a9d4ae9565b2b4e54943c5d89cce34734e35a3669d1ab073a3c3970d9b46ac6d70750da6cb661b6c86cd8d9b06d3636d0ea06d36398d9ab51b350d698d5a5ab48d969749aad36568d3666ab46b30a0d596ab3630
  decide +kernel

theorem part_llrlrlrlrlrlrllrrlrr : start.l.l.r.l.r.l.r.l.r.l.r.l.r.l.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x6e38d8dc9cce686dcc1b360dc7386ce706cd873398d9b1b99360e5cc736366c0e5a6b039b1b64de3887366d905b3636e26c369ab51b9c5c8399b5361b4d8da6ad40d9b06cdb236cd89b66c4366c6e7136cd883636b49b1b4d5a86d9d14dab4a1b713636b49b0dce2e46d9d141ad036ce366c1bb0f0d8dc9cce6c1b7306cd81cd8f0b731cd8da6c1b73606cd839b1b99373887366e641a6d4d8dce26c3726ad46f1c5c839b1b5361b5363726ad40d9b00d5b3626b2d691ad1b66c74365b3623749a0
  decide +kernel

theorem part_llrlrlrlrlrlrllrrlr : start.l.l.r.l.r.l.r.l.r.l.r.l.r.l.l.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.l.r.l.l.r.r.l.r (by decide +kernel) part_llrlrlrlrlrlrllrrlrl part_llrlrlrlrlrlrllrrlrr

theorem part_llrlrlrlrlrlrllrrl : start.l.l.r.l.r.l.r.l.r.l.r.l.r.l.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.l.r.l.l.r.r.l (by decide +kernel) part_llrlrlrlrlrlrllrrll part_llrlrlrlrlrlrllrrlr

theorem part_llrlrlrlrlrlrllrrrlll : start.l.l.r.l.r.l.r.l.r.l.r.l.r.l.l.r.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1b3371c2d5ab24d96cc5d236b46d9a1726cb9a8a3674a8dc71b8c746ce34d9c6b09ccd39c6c2d7524768ec355b237136b475a1721b2b4d6c574a0
  decide +kernel

theorem part_llrlrlrlrlrlrllrrrllrl : start.l.l.r.l.r.l.r.l.r.l.r.l.r.l.l.r.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x7b0f0e71ce2738e4371e1a78db0da6d0dc73683b4760367391b9a1cb939c635c9ce21cf0dc6d83c736c0ec760db1b46d346d8db0da6d06d9a36cd8039ce1b86e3639c1b39b0d9c6d8399b36c0d9c69b38d60738da9b710e71cda8399a738d8366cd86b55b287372366c366cd5072ea41b66c3b360d9b1c9b63436cd8766c1ad339a0d9ad35a1b366b41b36369366c6c86cd5a8e6cd0d6a80
  decide +kernel

theorem part_llrlrlrlrlrlrllrrrllrr : start.l.l.r.l.r.l.r.l.r.l.r.l.r.l.l.r.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x739b437383672738c73939c439e1b8db0739b81d8ec1b6368da68db1b61b4da0db3475b00e71cb91b8e5c8738ce746c3972738c1b6368db1ad8e0f1b46d8e9c0da6ca6c6d363583b1d86cd4e6b4039c6cdb21ce39b06cd371b06ce36c359d9439b1d361b38da0d5ac86cda8dc98e6c6dc4dac8365b30d9b354746cd9a3b2b0741b635a6b4366cd68366c6d26cd8d90db1ab51b366a1ab590d9b1ad35a1b3635a6b41ad4cd9a6a86b4d4da6ac20
  decide +kernel

theorem part_llrlrlrlrlrlrllrrrllr : start.l.l.r.l.r.l.r.l.r.l.r.l.r.l.l.r.r.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.l.r.l.l.r.r.r.l.l.r (by decide +kernel) part_llrlrlrlrlrlrllrrrllrl part_llrlrlrlrlrlrllrrrllrr

theorem part_llrlrlrlrlrlrllrrrll : start.l.l.r.l.r.l.r.l.r.l.r.l.r.l.l.r.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.l.r.l.l.r.r.r.l.l (by decide +kernel) part_llrlrlrlrlrlrllrrrlll part_llrlrlrlrlrlrllrrrllr

theorem part_llrlrlrlrlrlrllrrrlr : start.l.l.r.l.r.l.r.l.r.l.r.l.r.l.l.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1f63b03976e1d80e5cc6e369b4366cda0e69b89ce371078e3b1e0e71b4e61ce369cc1cb939935c9ce203f1c1f63b01b9cda1e70738d939c720e5ce1ce369c8dc6d390d727389ad37100f8f0738d68e71b435672d079b1ce60f1c6c9ce3647521e3c365b3439672c639cc7370751ab3658879c371b1b8d872d39683b70db0738d939c72365ccc4399b3639b072cd635a1b6370d97334365a6cb180
  decide +kernel

theorem part_llrlrlrlrlrlrllrrrl : start.l.l.r.l.r.l.r.l.r.l.r.l.r.l.l.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.l.r.l.l.r.r.r.l (by decide +kernel) part_llrlrlrlrlrlrllrrrll part_llrlrlrlrlrlrllrrrlr

theorem part_llrlrlrlrlrlrllrrrr : start.l.l.r.l.r.l.r.l.r.l.r.l.r.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1f98378e3719b06dce1e70738e4e71c80dbce1e38f1a7300db9c3b83666cc1d8dc731b3986b3581d8d9b1b360d738dc1acd635a06e66ccd837398f30d66c0db36366c1d98d9b1b3600ece1ce39c51e38e71b89ce437169cdb0e6d0f1cda0ec78078b4e7387384e6c786cd8d68d9cd074bd1c0e7386e1b8d8e706ce6c3671b60db36c0d9c69b363581b66c3b360d9b1cd83b361d9b06b6807938f34e1b9c6683729e718c7663671b3358dcc0ec71b63b074bb1e007370e70b66738e1366c6b46ce68746371c6e386b46ce34d9c6b09ce358d43666e316752e46b2b65b314395d8e3927363c3568c7334d68d99ac6d98750d74e186b2d35a5a8d96b526cd39b0b900
  decide +kernel

theorem part_llrlrlrlrlrlrllrrr : start.l.l.r.l.r.l.r.l.r.l.r.l.r.l.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.l.r.l.l.r.r.r (by decide +kernel) part_llrlrlrlrlrlrllrrrl part_llrlrlrlrlrlrllrrrr

theorem part_llrlrlrlrlrlrllrr : start.l.l.r.l.r.l.r.l.r.l.r.l.r.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.l.r.l.l.r.r (by decide +kernel) part_llrlrlrlrlrlrllrrl part_llrlrlrlrlrlrllrrr

theorem part_llrlrlrlrlrlrllr : start.l.l.r.l.r.l.r.l.r.l.r.l.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.l.r.l.l.r (by decide +kernel) part_llrlrlrlrlrlrllrl part_llrlrlrlrlrlrllrr

theorem part_llrlrlrlrlrlrll : start.l.l.r.l.r.l.r.l.r.l.r.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.l.r.l.l (by decide +kernel) part_llrlrlrlrlrlrlll part_llrlrlrlrlrlrllr

theorem part_llrlrlrlrlrlrlr : start.l.l.r.l.r.l.r.l.r.l.r.l.r.l.r.ok := by
  apply Work.checked _ 0x6b68d9ab9c46d469b369e16b48d9ce2da7610d68369b2b66af1c46da86c0f38e70e71ce0ea1e71cc738e70473879c6e1b8dc1b2e643ce39c39c7383a839c0
  decide +kernel

theorem part_llrlrlrlrlrlrl : start.l.l.r.l.r.l.r.l.r.l.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.l.r.l (by decide +kernel) part_llrlrlrlrlrlrll part_llrlrlrlrlrlrlr

theorem part_llrlrlrlrlrlrrll : start.l.l.r.l.r.l.r.l.r.l.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x763b1b38e836a6d690dd61b50ea8d69ad1ab1b368d6a13ab91b362733366c46e93651e58d9c743ab646cd88dad26d6905acd4cd66ab1ab08d96969ab64a35ab51ccd8ce1d72d0eb46cd8d6836a6d690e9d686d4356b23669ad1ab51b36c366a11aad365c97520
  decide +kernel

theorem part_llrlrlrlrlrlrrlr : start.l.l.r.l.r.l.r.l.r.l.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x1fc84d738d9b0f80fce05bb38372d99b036cb66c1b66c6cd80dd9c1b666ce366c01e399cb94f3260f30e5a9d4c6cd8e6724e71e1ab461b35635966b4b5073396a7530d99b35600d6ce3c1e366c3e0e69b346b51cd3506e6c786ce366c0de2d9b0738f0b66d1acd6b06cd61b36366c03e46ec5b636036cd3586d9b1d0753c86d69b3635a0e7640d9d3a1e2ec4d99a39a66b46b4cd581b5356a3699c6cd693a8726b2d906cdd3a0d99b5356a06b3534d99ac6ac03f64278b99b31ce07d0b6b61c78399b31e1ccd98d5a8e66b00
  decide +kernel

theorem part_llrlrlrlrlrlrrl : start.l.l.r.l.r.l.r.l.r.l.r.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.l.r.r.l (by decide +kernel) part_llrlrlrlrlrlrrll part_llrlrlrlrlrlrrlr

theorem part_llrlrlrlrlrlrrr : start.l.l.r.l.r.l.r.l.r.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1b94e3ad9721dc71ce1ab641ce1eb1ace97620ec0
  decide +kernel

theorem part_llrlrlrlrlrlrr : start.l.l.r.l.r.l.r.l.r.l.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.l.r.r (by decide +kernel) part_llrlrlrlrlrlrrl part_llrlrlrlrlrlrrr

theorem part_llrlrlrlrlrlr : start.l.l.r.l.r.l.r.l.r.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.l.r (by decide +kernel) part_llrlrlrlrlrlrl part_llrlrlrlrlrlrr

theorem part_llrlrlrlrlrl : start.l.l.r.l.r.l.r.l.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.l (by decide +kernel) part_llrlrlrlrlrll part_llrlrlrlrlrlr

theorem part_llrlrlrlrlrrll : start.l.l.r.l.r.l.r.l.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1d4b2d9752c975268e5c8e9596ad92b5256ad9299b2d99a2e9356c94d397526c6c6ad96c9397523616aea649b2d99a2e91ac2ea4d596ad92b5314d84
  decide +kernel

theorem part_llrlrlrlrlrrlrl : start.l.l.r.l.r.l.r.l.r.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x6da76136cb923637326da6d846cc2d695a96b62b949397526c6c6d9724e5d48d85ab5648ea568dcc9b64da1cdb216ce2d3534da6b1ab09b9a6d84db2d9236378c9b9a6d846d30ba56a5ace94c46cb64aea50e8d5d2b24d96ccd169ab64a69cba93636356cb649cba91b0b56ac9365b3345a3585d2358f15b35a8e68d86dce236c9b439b642d66b1a6cd6356846b4b4d96c947a8ad9ad47346b58356c9ad8ba41b2d91ad2b52d65a6ca626e69b61356cb648d8dd8e26e69b611ba4c2e95a96b3b14c4e5d49b1b1ab65b24e5d48d85ab5648ea568dab9c46d64d7521b536ad6905acd6356359ac6ad431b9a6d84d5b2d92398dd8e26e69cd846ba9382ec56a5acec53446cb64aea50ea365ab491ad64ad42
  decide +kernel

theorem part_llrlrlrlrlrrlrr : start.l.l.r.l.r.l.r.l.r.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x6b2ea4b572c9a2d9752c936356c6c5cb2ea4cd972d26c26c2
  decide +kernel

theorem part_llrlrlrlrlrrlr : start.l.l.r.l.r.l.r.l.r.l.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.r.l.r (by decide +kernel) part_llrlrlrlrlrrlrl part_llrlrlrlrlrrlrr

theorem part_llrlrlrlrlrrl : start.l.l.r.l.r.l.r.l.r.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.r.l (by decide +kernel) part_llrlrlrlrlrrll part_llrlrlrlrlrrlr

theorem part_llrlrlrlrlrrrlll : start.l.l.r.l.r.l.r.l.r.l.r.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1ab64ad4cd6a565b2e68ba4d6a5345d26ad64a68
  decide +kernel

theorem part_llrlrlrlrlrrrllrlll : start.l.l.r.l.r.l.r.l.r.l.r.r.r.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x73637389b6710e71b993738839c6c738e60dad271b361b3715b286dc4dad2366c36732e4dc506b50d9b91b5a4dc86cd8db389b5a41b34e66c1b35a3a399b346b5950e835ad271b1b5b135d2361d46baa49b2e668ba439c6d4dcc8738d9b50738e70dc6e06e64db88d9b0d99b365a0d9b991b361b5a4d8d9b03566cb073637389b6710e71b9c4dce20e71b1ce3983749c6cd86cdc57286dc4dd2366c36732cdc506b641b66c4dad236636ce26d9b11cb5a4e0e5c8d6b4ad466cd715ad28c4dd271b1b5a4dd2361d46ba920e9596ad92ba530e959aaad6566a4ae9469ab64ba4e94dc56ca6b466cb4dc535a3a5515aad959a4a3518
  decide +kernel

theorem part_llrlrlrlrlrrrllrllrl : start.l.l.r.l.r.l.r.l.r.l.r.r.r.l.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x6cb4d968d8db1ccb472d30d9b1ab51b36356a0d6a74356ac96b548d96c9749ccad36568d3666cad1d2ac28ea6568db1b61b2d3a5a1b4db0da6e2d06cd8d69a8d9b1b35a06cb6635721ab52d66a68b5696cd4d11ccd36c9b46c2d5ab24d99b31b2b4d51b33663995a6cad0751ad521b2d93556ad48b3752835a8
  decide +kernel

theorem part_llrlrlrlrlrrrllrllrrl : start.l.l.r.l.r.l.r.l.r.l.r.r.r.l.l.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1acba4d972534d96b49cb4ba46b0
  decide +kernel

theorem part_llrlrlrlrlrrrllrllrrrl : start.l.l.r.l.r.l.r.l.r.l.r.r.r.l.l.r.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x6e39c39ce0d98e6731b3637326c1cb98e69b3606b360e71b361ce39b073639c1b3366c36e26c6d69360e66cc6e64d8db89b0365a72d0366d91b6c76136cd8e6c21b36378e26db1d841b1b5a4d8da6ad43738a6e5a50db89b1b5a4d86e717236ce2835a1b9c4db388d5ad89cb5a436c9b9c46d9b1356b620d8dccb91b9c51ea531b4d5a8dce2e436b4a7a50740
  decide +kernel

theorem part_llrlrlrlrlrrrllrllrrrr : start.l.l.r.l.r.l.r.l.r.l.r.r.r.l.l.r.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x738e6c39c73839c6e0e66cd86e713636b49b07336637326c6dc4d81cb4e5a0e71b37321ce366d41b8dc366e06e64d8db89b0da6c6d968366c6e64d86d6936369b03659b2c0dce26db1e11ab65b344e5ab6486d4de388db3639b09ab65b3441b1b9972374f0a3d4a6369ab1b99721b9694f5283a1b66c4dad88d98db389b66c472d69360e5a36b4a7a51a6e9c536b4a3610
  decide +kernel

theorem part_llrlrlrlrlrrrllrllrrr : start.l.l.r.l.r.l.r.l.r.l.r.r.r.l.l.r.l.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.r.r.l.l.r.l.l.r.r.r (by decide +kernel) part_llrlrlrlrlrrrllrllrrrl part_llrlrlrlrlrrrllrllrrrr

theorem part_llrlrlrlrlrrrllrllrr : start.l.l.r.l.r.l.r.l.r.l.r.r.r.l.l.r.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.r.r.l.l.r.l.l.r.r (by decide +kernel) part_llrlrlrlrlrrrllrllrrl part_llrlrlrlrlrrrllrllrrr

theorem part_llrlrlrlrlrrrllrllr : start.l.l.r.l.r.l.r.l.r.l.r.r.r.l.l.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.r.r.l.l.r.l.l.r (by decide +kernel) part_llrlrlrlrlrrrllrllrl part_llrlrlrlrlrrrllrllrr

theorem part_llrlrlrlrlrrrllrll : start.l.l.r.l.r.l.r.l.r.l.r.r.r.l.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.r.r.l.l.r.l.l (by decide +kernel) part_llrlrlrlrlrrrllrlll part_llrlrlrlrlrrrllrllr

theorem part_llrlrlrlrlrrrllrlrlll : start.l.l.r.l.r.l.r.l.r.l.r.r.r.l.l.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1d2b36a9534d5b25d274a6cb66a2b6a51a8
  decide +kernel

theorem part_llrlrlrlrlrrrllrlrllrl : start.l.l.r.l.r.l.r.l.r.l.r.r.r.l.l.r.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1ce369c8dc73683972738e1b4e4e7183c6d86d8da1cdc36c6d81b66c3b606d3536369b46b0d9a9cd680e7873398738e5cc1cce366d0e719ccd81b63b1c39969acb0db1d3478d39c5c0d96b3436cd1d9b06ab69039b1b4c738db26e41b2d91b38e8d58d9c6d86ae0e86d93723636a6d91b0ea3ca99b55ca311b3635a6b4366c6b4d68359a99b358d50d9a6a6cd8d5a1366c6b351b3635a6b06ab5691aad6920
  decide +kernel

theorem part_llrlrlrlrlrrrllrlrllrr : start.l.l.r.l.r.l.r.l.r.l.r.r.r.l.l.r.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1cf0da730e71b4e60e5c9b361cb9399b036c6d86d39686d8db0da6ad073668db3606cb59a355b20dc6e1b372366c1e370e66cd07334db271b0da9d681cd37163563b1b1ae386cb4e9435a8dac6d687036c9c6c6cdb2361d1ab2d6794689b33699a2d7246cd8d69ab2366c6b4d60d56ad2355ad24d9a72ad1b36356a8660
  decide +kernel

theorem part_llrlrlrlrlrrrllrlrllr : start.l.l.r.l.r.l.r.l.r.l.r.r.r.l.l.r.l.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.r.r.l.l.r.l.r.l.l.r (by decide +kernel) part_llrlrlrlrlrrrllrlrllrl part_llrlrlrlrlrrrllrlrllrr

theorem part_llrlrlrlrlrrrllrlrll : start.l.l.r.l.r.l.r.l.r.l.r.r.r.l.l.r.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.r.r.l.l.r.l.r.l.l (by decide +kernel) part_llrlrlrlrlrrrllrlrlll part_llrlrlrlrlrrrllrlrllr

theorem part_llrlrlrlrlrrrllrlrlr : start.l.l.r.l.r.l.r.l.r.l.r.r.r.l.l.r.l.r.l.r.ok := by
  apply Work.checked _ 0x763c3ce7836e0379c3b839c78d86e3c700ee1d8763b0736369b60e71b4da0da69b26d393641e70f383ce1e70371b86e4d8db06e370db1b93606b4cd69a80e5db87607c3c3b39e0e738078e3c70e71b4da1ce369b41b4e4e64e7273883ce1dc1dc3b07370da6cd839c6d36683969b272e4d900f34e6c1ce358f1c6b0e8738d5b236699b34c46cd8e6c2d69365b345d21db1b60e71ad1cf0d686b583b34d9a1cd8d39c6a30e6c6d8751ab36589b8d8d9b0b5a40
  decide +kernel

theorem part_llrlrlrlrlrrrllrlrl : start.l.l.r.l.r.l.r.l.r.l.r.r.r.l.l.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.r.r.l.l.r.l.r.l (by decide +kernel) part_llrlrlrlrlrrrllrlrll part_llrlrlrlrlrrrllrlrlr
