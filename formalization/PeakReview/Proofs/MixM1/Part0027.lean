module

public import PeakReview.Proofs.MixM1.Part0026

/-! Mixed root 1, leaves 529545 through 549511 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M1

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_llrlrlrlrlrrrllrlrrll : start.l.l.r.l.r.l.r.l.r.l.r.r.r.l.l.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1ce8d8e74730b4d5ac972365b31749ae8a3a9568e71ce1ce39c16ad926b53366b1ac2c7334e71c2d5ab24ec785c86cb662b35d4a0
  decide +kernel

theorem part_llrlrlrlrlrrrllrlrrlrl : start.l.l.r.l.r.l.r.l.r.l.r.r.r.l.l.r.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1e38e71b89cd0f169cdb0e6d0e6d83b1c0e73879c1cda39c4e71ce21ce3c6d839b703b1c36c6d1b4d1b636c369b41b668ed8039cda87387638738e70e71ce0d86ce68d9c6ce0d9b3670366a69b363583b361d6c1aea0738d9b6439c736a0e669b8d8366b1b61aceca1cd369b0d9c6d06cb564366cd87366c1b3635a36c6d06cd68db3435a80
  decide +kernel

theorem part_llrlrlrlrlrrrllrlrrlrr : start.l.l.r.l.r.l.r.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1ce70f3839b47389ce39c43b1cdb0736e076386d8da369a371b61b4da0eb4760371b4da1b8e6d06d368e718da6d1ce3078db0db1b439b86d8db036cd876c0da69b1b4da35873536b4039b86e668db38c1ce36a6e7181d9b0ed81d368d8e6d1cc3c706cd63670d66a39a6cd61b38d60d96b2366b46d9a1ad0736a36c9c39b1b64dac8365b30d9c6d1ab1b38db0d5c1d0d9b1b38d9a1b6367381b34d3669ac1b34d4da6b420
  decide +kernel

theorem part_llrlrlrlrlrrrllrlrrlr : start.l.l.r.l.r.l.r.l.r.l.r.r.r.l.l.r.l.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.r.r.l.l.r.l.r.r.l.r (by decide +kernel) part_llrlrlrlrlrrrllrlrrlrl part_llrlrlrlrlrrrllrlrrlrr

theorem part_llrlrlrlrlrrrllrlrrl : start.l.l.r.l.r.l.r.l.r.l.r.r.r.l.l.r.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.r.r.l.l.r.l.r.r.l (by decide +kernel) part_llrlrlrlrlrrrllrlrrll part_llrlrlrlrlrrrllrlrrlr

theorem part_llrlrlrlrlrrrllrlrrr : start.l.l.r.l.r.l.r.l.r.l.r.r.r.l.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x7d8f0397b1d80db8d9b436736839c6e2738e41e38e70e71b4da1ce369b41cda39939b1ce203e47d8f01b73879c1ce3939c683a6e369b436736839c6e2738d900f31ce39c371ce0d99b307b1e0e786b4738da1ad6073396c359ac4db1e1d46ace5886d9ce1ce706ccd983e38738da39c730d672d03b386cd8d68738d97343966b180
  decide +kernel

theorem part_llrlrlrlrlrrrllrlrr : start.l.l.r.l.r.l.r.l.r.l.r.r.r.l.l.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.r.r.l.l.r.l.r.r (by decide +kernel) part_llrlrlrlrlrrrllrlrrl part_llrlrlrlrlrrrllrlrrr

theorem part_llrlrlrlrlrrrllrlr : start.l.l.r.l.r.l.r.l.r.l.r.r.r.l.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.r.r.l.l.r.l.r (by decide +kernel) part_llrlrlrlrlrrrllrlrl part_llrlrlrlrlrrrllrlrr

theorem part_llrlrlrlrlrrrllrl : start.l.l.r.l.r.l.r.l.r.l.r.r.r.l.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.r.r.l.l.r.l (by decide +kernel) part_llrlrlrlrlrrrllrll part_llrlrlrlrlrrrllrlr

theorem part_llrlrlrlrlrrrllrrll : start.l.l.r.l.r.l.r.l.r.l.r.r.r.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1b4e36636c9b1b6938365b235a99b35a31399b1ce361d46b48d5b256a366d91b5b137486cd8db389b5a41ccd39c6c1b35a36a8e66cd1ad6560e86ce398dc9c6e938365b235a99b35a311b336668ba4d5b250d6a355b3a54c4
  decide +kernel

theorem part_llrlrlrlrlrrrllrrlr : start.l.l.r.l.r.l.r.l.r.l.r.r.r.l.l.r.r.l.r.ok := by
  apply Work.checked _ 0x1cd8de389b6c7610e71b99378e20e71b1b8d836b26c6e9361b9c536ca1b9c4d8dac9b0dab46e7141ad50d9b646d6c4dad21b3636ce26d6c41ccd39c6c1b6368dd298da6c6d86d94f4a0e835ab649b46c6d96cd135ab648d86b46cbd29926cd3666c2ea439c6cdcc8738d9b06cdc366c1b64d8dce26c3749b1b568366c6e64d86d69363749b03659b2c1cd8dce26d9c439c6e64dce20e71b1ce39836b26c6d361b9c536ca1b713636b49b0dab46e7141ad41b9b1b6136cb6688d98dd8f09b9b1b611cb56c9360d636b4a7a51a6e9e14dad28d84d6b49b1b1b5b135ad2361d1b2f4a6483a95972e4aea530d96c9aab56a459ba9469cb4cd365a74b46c356a5b3535433a53a95aacb6569a928d584
  decide +kernel

theorem part_llrlrlrlrlrrrllrrl : start.l.l.r.l.r.l.r.l.r.l.r.r.r.l.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.r.r.l.l.r.r.l (by decide +kernel) part_llrlrlrlrlrrrllrrll part_llrlrlrlrlrrrllrrlr

theorem part_llrlrlrlrlrrrllrrrll : start.l.l.r.l.r.l.r.l.r.l.r.r.r.l.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1b636c39b1b60dc6d86d93639b035ac66cda343669b4d4d86b4b669a8636c78c6cd686d8e98d9b341d4c6cb662ea90d5b25a74a6e2b94b59a6ca6a2bcaa50dc6e1b336c9b078dc399b306cd8d6a396c6cda06d3568d8db1b46b4c36c6b46cd9a0d6a741b6368d9b34371b61b93366c0d96cc6c365669b2d3594d85ab5a886cce668b56c9356c968e66c6cab46ce63565ca874726cad2d69a8a0d56cd30
  decide +kernel

theorem part_llrlrlrlrlrrrllrrrlr : start.l.l.r.l.r.l.r.l.r.l.r.r.r.l.l.r.r.r.l.r.ok := by
  apply Work.checked _ 0x6f3879c1ce366d0e71cd80db9c3738399ac738d9a03ce1e70798f381b998db8c36671ccc371b9986b36366703666ccc1d8f30ec760da6d1b386d8da369b06ad90379c3b8371e361b8e7806f3879c1ce369b0e71b368079c3ce0f38770371b86d96359b06cdc36c6d9606cd34d9a6a0f3879c1e63ce06e6636c36c6d0dc6d873636c0d99acc039c66cb5989d3a2ea46ad92b4756c8d9a67363613c7866ad662365b345d26ad4a0
  decide +kernel

theorem part_llrlrlrlrlrrrllrrrl : start.l.l.r.l.r.l.r.l.r.l.r.r.r.l.l.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.r.r.l.l.r.r.r.l (by decide +kernel) part_llrlrlrlrlrrrllrrrll part_llrlrlrlrlrrrllrrrlr

theorem part_llrlrlrlrlrrrllrrrrll : start.l.l.r.l.r.l.r.l.r.l.r.r.r.l.l.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1ab64e2cd8d366733459d29d4ada51ab0
  decide +kernel

theorem part_llrlrlrlrlrrrllrrrrlrl : start.l.l.r.l.r.l.r.l.r.l.r.r.r.l.l.r.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x6e369b43678da0da6d1ce31b368e710f46d86e71b0da1cf0dad86d81d9b0ed81b4d36369b46b0e6a6d680e71b4da1ce369b41b4e4d9b0da7273381b636c369cb4371b61b4da0e6cd86d9b0365ad346ad980dad86e7186d9b1c356b621ba36b0db38d86d9b181cd9b0db3606d34d369b46c3741b38d63563671b386ad43a3669a9b4d6846d936c8d8d9b711b0d6a35719acf28d1366c6cd351b363669b341aad691aad6920
  decide +kernel

theorem part_llrlrlrlrlrrrllrrrrlrr : start.l.l.r.l.r.l.r.l.r.l.r.r.r.l.l.r.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x738da6d0e71b4da0da7346cd86d368e660dccd61b61b5a4e5a1bcc36c36cd89b41cd9b0db3606cb5a9a365b303c6e1cd36c9b073c369cd06b6366a39a6c6cd81b4da3636c6d1cb4c369ad1b366835a9d40db38d686d9b1872d69361b9c73836ce30dad89b2d6906cd9a366cd81b2d66361ab53359a9a2d56b491b34dc99b0b56ac9366c6aad46cd8d5a874720
  decide +kernel

theorem part_llrlrlrlrlrrrllrrrrlr : start.l.l.r.l.r.l.r.l.r.l.r.r.r.l.l.r.r.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.r.r.l.l.r.r.r.r.l.r (by decide +kernel) part_llrlrlrlrlrrrllrrrrlrl part_llrlrlrlrlrrrllrrrrlrr

theorem part_llrlrlrlrlrrrllrrrrl : start.l.l.r.l.r.l.r.l.r.l.r.r.r.l.l.r.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.r.r.l.l.r.r.r.r.l (by decide +kernel) part_llrlrlrlrlrrrllrrrrll part_llrlrlrlrlrrrllrrrrlr

theorem part_llrlrlrlrlrrrllrrrrr : start.l.l.r.l.r.l.r.l.r.l.r.r.r.l.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x78e3b70db03d87c1d9cd86ce7803b8761e3c1ce36c6d839c6d8da0da6c6c9b368d9079c3ce0ee1dc0dc6e1b658d66b06cdc36c6d9606cd8d366c6a0397b1d81e38f39c36e01e38e639c6d8da1ce371b41cd8e64e71b883b8761d8f0736369b60e71b4da0da6c6c9b4da36403d3c1ce3668e71b360e875c8e69b1ce3611b6370b5a93667345d21f1c39c7361ce39c1b2d983b4db0738d639c6b43a0f1c6b46b396273636c2d6a40
  decide +kernel

theorem part_llrlrlrlrlrrrllrrrr : start.l.l.r.l.r.l.r.l.r.l.r.r.r.l.l.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.r.r.l.l.r.r.r.r (by decide +kernel) part_llrlrlrlrlrrrllrrrrl part_llrlrlrlrlrrrllrrrrr

theorem part_llrlrlrlrlrrrllrrr : start.l.l.r.l.r.l.r.l.r.l.r.r.r.l.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.r.r.l.l.r.r.r (by decide +kernel) part_llrlrlrlrlrrrllrrrl part_llrlrlrlrlrrrllrrrr

theorem part_llrlrlrlrlrrrllrr : start.l.l.r.l.r.l.r.l.r.l.r.r.r.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.r.r.l.l.r.r (by decide +kernel) part_llrlrlrlrlrrrllrrl part_llrlrlrlrlrrrllrrr

theorem part_llrlrlrlrlrrrllr : start.l.l.r.l.r.l.r.l.r.l.r.r.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.r.r.l.l.r (by decide +kernel) part_llrlrlrlrlrrrllrl part_llrlrlrlrlrrrllrr

theorem part_llrlrlrlrlrrrll : start.l.l.r.l.r.l.r.l.r.l.r.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.r.r.l.l (by decide +kernel) part_llrlrlrlrlrrrlll part_llrlrlrlrlrrrllr

theorem part_llrlrlrlrlrrrlr : start.l.l.r.l.r.l.r.l.r.l.r.r.r.l.r.ok := by
  apply Work.checked _ 0x6b6678f037389d2c6d4d697486b1cb34dc5a6c35720d6e706ce9e16b48d9ce2e9e10d8d5b89d2c6d4d696872e40f334e71b09d96cc4731e71cc738e704d7334e71b08e740
  decide +kernel

theorem part_llrlrlrlrlrrrl : start.l.l.r.l.r.l.r.l.r.l.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.r.r.l (by decide +kernel) part_llrlrlrlrlrrrll part_llrlrlrlrlrrrlr

theorem part_llrlrlrlrlrrrrll : start.l.l.r.l.r.l.r.l.r.l.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1b5a4d96358dad89b5a46b42d5ab24e9596b8b4e94d168d63c6cd89b5b11b4d1d36718eb46cd88dad26e905ab52d69a9a2732d69396c5a35636cd89b8e2d691ad42d5ab246ad92b50
  decide +kernel

theorem part_llrlrlrlrlrrrrlrllll : start.l.l.r.l.r.l.r.l.r.l.r.r.r.r.l.r.l.l.l.l.ok := by
  apply Work.checked _ 0x1b4da9b439b4366cd86d83669cd86c369ac6c6cd1d1b34d4d9b2236c6d86cb4e5a1b4db0da6cb41b36359a8d9b1b3606cb64d686ad4b59a9a2d5a5b35310d65b4d1ab52da69aa199b2d93556ad48b0d69b33472d68e96c1b6369b439b60d9b361b60e669e361cc366b1ac6cd68746cd8d4d9ad087338d9a9d439365c8d666cd346ad4b66a6a8660d596ad48
  decide +kernel

theorem part_llrlrlrlrlrrrrlrlllr : start.l.l.r.l.r.l.r.l.r.l.r.r.r.r.l.r.l.l.l.r.ok := by
  apply Work.checked _ 0x78e34e6c6d3687366d06cd8d9b0367386e706c6d368d6c6cd960d9b46d35b0366c6cd80e71b537388739b505ad8d6cb0d6c72bc8366b61ad8d56c0d99b341b36a36d8f09b9b1cd8439b1b9c4db63b082d6b2c6cb3586b3b146b658d6b2c395e46b06cb640dcd8f0db1b078e36366d1b4da1b366d06cd8d9b01ce3c2db1acd6c1b3586cd8d9b039b1b5378e21ce6d416b635b8b0d56c72bc8369ad86b58d56d40d9a6cd8036cd366c26cb5a46d1b66c6ce18db3623c9a0
  decide +kernel

theorem part_llrlrlrlrlrrrrlrlll : start.l.l.r.l.r.l.r.l.r.l.r.r.r.r.l.r.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.r.r.r.l.r.l.l.l (by decide +kernel) part_llrlrlrlrlrrrrlrllll part_llrlrlrlrlrrrrlrlllr

theorem part_llrlrlrlrlrrrrlrllr : start.l.l.r.l.r.l.r.l.r.l.r.r.r.r.l.r.l.l.r.ok := by
  apply Work.checked _ 0x6e6c5ce70e70378b661ce2b66b35b07358738d8e71b00fc46f1733036b361b671b38473a1b56cd360e70396ce1b1b9939749b3606cd8d6c364e671b34e869b321b36c3b31b1b4d981ad35335a6b46ac0
  decide +kernel

theorem part_llrlrlrlrlrrrrlrll : start.l.l.r.l.r.l.r.l.r.l.r.r.r.r.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.r.r.r.l.r.l.l (by decide +kernel) part_llrlrlrlrlrrrrlrlll part_llrlrlrlrlrrrrlrllr

theorem part_llrlrlrlrlrrrrlrlrl : start.l.l.r.l.r.l.r.l.r.l.r.r.r.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1f2378b9b1b606dce1e70738d8dc6c036f19ce399b00ddc3c39c6738c1b9ce1ce706ccd981b66c6cd86b60ec6cd8d681b5b8ce60ddc3b0d99b3036cd8d8d9b074d9b1ad803b3872f1478e39c789cd0dc9b1cdc39b439c3c701b938e761b84e6c787363639a1ae60dc9cda8d86e61ce39c39c738346ce68d9c6ce0d9b367035a66cd8d83b361d9c1aea01d9c39cbc50e59e4c6e4e39ce1ce139b1e1cd8d68d9b072f47401b4e4da365b24d9b1b1b36858dc5ce26cb711ab649ad4cd9a68b0e5a59d29b2d92b0d9c72d27333568c6b71368d99ccc4d9b1ad1b39a1d186cb35a58d99c9675280
  decide +kernel

theorem part_llrlrlrlrlrrrrlrlrr : start.l.l.r.l.r.l.r.l.r.l.r.r.r.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1fc60b79c35ccd81b96d8d836cd8d8d9b01bce0dcb6c6c03c7938e59b941e706b36a3671cb49cad690d9b1b2cd650e71cb536a1cd8d9ab00
  decide +kernel

theorem part_llrlrlrlrlrrrrlrlr : start.l.l.r.l.r.l.r.l.r.l.r.r.r.r.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.r.r.r.l.r.l.r (by decide +kernel) part_llrlrlrlrlrrrrlrlrl part_llrlrlrlrlrrrrlrlrr

theorem part_llrlrlrlrlrrrrlrl : start.l.l.r.l.r.l.r.l.r.l.r.r.r.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.r.r.r.l.r.l (by decide +kernel) part_llrlrlrlrlrrrrlrll part_llrlrlrlrlrrrrlrlr

theorem part_llrlrlrlrlrrrrlrrlll : start.l.l.r.l.r.l.r.l.r.l.r.r.r.r.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1ab5b137168d8db3631ab472cc366c6ad46cd8d5a83a9d0d5d2b25d523969a69b2d35a5a361ab52d9a9aa19d28ea55a8dce31b61b2d6939686cdb0dad26cb41b36366a366c6cd81b2d935a1ad2b52d5a6a68b5696b5246ad37168d8db1ccb472d30d9b1ab51b36356a0d6a74356ac975486cb64d55ab522cea5435a8
  decide +kernel

theorem part_llrlrlrlrlrrrrlrrllrl : start.l.l.r.l.r.l.r.l.r.l.r.r.r.r.l.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x6cba935a534d5b2d926cba46b0
  decide +kernel

theorem part_llrlrlrlrlrrrrlrrllrr : start.l.l.r.l.r.l.r.l.r.l.r.r.r.r.l.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x738e6c371ce0d98da6d86ce716366b2c1b4da35ab1b39c581b36366c0e71b37321ce366c1b3639c1ad58d9ce2c35674b1cb3a0d6c6b6586cd658d9674b035a69b4d80dcc9bb1e11b65b344e5ab6486d4dcc8dcd8db09b65b3441a72cf2366395a8d56b1cb3c874ae50ea1b6c6d84db2d9a23698dd8f09b9b1b611cb56c936836359ca69b33a58d584367386e706c6d368d6c6b560d9b46d35b0366c6cd81ce39b0dc738371b0da6b61b39c58d9acb06d368d6cb1b39c581b4d8d9b01b36a3763c26e6c6d8439b1b9936d8f082d6b2c6cad61ace946b658d6b2c395e46b06cb6437389bb1e11b65b344e5ab6486d4dce2373636c26d96cd106c72cf2366395a3659ac72cf21d8ad43a80
  decide +kernel

theorem part_llrlrlrlrlrrrrlrrllr : start.l.l.r.l.r.l.r.l.r.l.r.r.r.r.l.r.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.r.r.r.l.r.r.l.l.r (by decide +kernel) part_llrlrlrlrlrrrrlrrllrl part_llrlrlrlrlrrrrlrrllrr

theorem part_llrlrlrlrlrrrrlrrll : start.l.l.r.l.r.l.r.l.r.l.r.r.r.r.l.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.r.r.r.l.r.r.l.l (by decide +kernel) part_llrlrlrlrlrrrrlrrlll part_llrlrlrlrlrrrrlrrllr

theorem part_llrlrlrlrlrrrrlrrlrl : start.l.l.r.l.r.l.r.l.r.l.r.r.r.r.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x7336b26c37360d969ae435669cc6cd5366a18dce26d9b186ad693961b3738c36b26cb5a41b36366a366c6cd81b2d93586b2ba52d59ad298d5a96b5230d9aad9466cd535a19a6cb64d55ab5228d9b1b361cba4d986cdab5a43d4366cd8760d9a7386c3569b1cc6cd354d9a8686d368db435a364d65b346ad4b59a19a0d596ad48
  decide +kernel

theorem part_llrlrlrlrlrrrrlrrlrr : start.l.l.r.l.r.l.r.l.r.l.r.r.r.r.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x78e2db1b63687361ce39c39c7380d9ce1b9c1b1b4da36c6b560d9b46d35b0366c6cd8736366c03b1b37321cdb05ab635ab0d9b169aba0db1ad8738b635b0365ccd06cd8dd8f09b9b1b610e6c6e64dd8f082d6cb1aad61ace946b5635acb0e5791ac1b2d90378b9ce1ce078e2e6c6cda1cdb0738e6c39c738078ad9b4d6c1cd8738d8f1c0e71b37321cdb05ad8d6cb0d6c72bc8366b61ad8d6c0d99ccd00db2e6626d96c91b1b99c733136ccd9a23a60
  decide +kernel

theorem part_llrlrlrlrlrrrrlrrlr : start.l.l.r.l.r.l.r.l.r.l.r.r.r.r.l.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.r.r.r.l.r.r.l.r (by decide +kernel) part_llrlrlrlrlrrrrlrrlrl part_llrlrlrlrlrrrrlrrlrr

theorem part_llrlrlrlrlrrrrlrrl : start.l.l.r.l.r.l.r.l.r.l.r.r.r.r.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.r.r.r.l.r.r.l (by decide +kernel) part_llrlrlrlrlrrrrlrrll part_llrlrlrlrlrrrrlrrlr

theorem part_llrlrlrlrlrrrrlrrrlll : start.l.l.r.l.r.l.r.l.r.l.r.r.r.r.l.r.r.r.l.l.l.ok := by
  apply Work.checked _ 0x6cb64dc5b23356b258d99ccd15d28ea55a8d96e272dc46ad926b4cda69a2c732d93717323356b25a1b2d92b3a950
  decide +kernel

theorem part_llrlrlrlrlrrrrlrrrllrl : start.l.l.r.l.r.l.r.l.r.l.r.r.r.r.l.r.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1e38e71ad1cda0dc9b1d8e70e70e60dce1e7073639c4e71b8872e6d6c1b0d78c36c6d1b4d1cdb0e6d0768ec0372736361b98738e70e71ce09b6368d5a6ce0d9b6367035a66d34d0ecd8761b81ce38dccd1b671b06cd839726cdccd0db039b46c73a398738366c6ce1acd46d366b0d9c6b06ad64735a36cd0d680
  decide +kernel

theorem part_llrlrlrlrlrrrrlrrrllrr : start.l.l.r.l.r.l.r.l.r.l.r.r.r.r.l.r.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1b9c3ce0e7872e4738d720dc9cdad8361b4e61b4da369a39b61cda0ec780dc6e3686ce6e06d368e718f1b47388738e3738d86d9b11b360e719b5a3738d836c0da6d1b1b4da3586d4dad00e5cc6e64dce360d9b072e4d9b99a1b607368d8e71cc3986b4d8d9c366c5a6a36c6cd8738d8d358356b239ad1b6686d06cdad0da36cd8e1b5b11b360e6c6c6e71b0db3638366c0da69a6d368d86e0d9c6b1ab1b38d9c356a1d1ad35366b420
  decide +kernel

theorem part_llrlrlrlrlrrrrlrrrllr : start.l.l.r.l.r.l.r.l.r.l.r.r.r.r.l.r.r.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.r.r.r.l.r.r.r.l.l.r (by decide +kernel) part_llrlrlrlrlrrrrlrrrllrl part_llrlrlrlrlrrrrlrrrllrr

theorem part_llrlrlrlrlrrrrlrrrll : start.l.l.r.l.r.l.r.l.r.l.r.r.r.r.l.r.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.r.r.r.l.r.r.r.l.l (by decide +kernel) part_llrlrlrlrlrrrrlrrrlll part_llrlrlrlrlrrrrlrrrllr

theorem part_llrlrlrlrlrrrrlrrrlr : start.l.l.r.l.r.l.r.l.r.l.r.r.r.r.l.r.r.r.l.r.ok := by
  apply Work.checked _ 0x7e383ec76036e366c367360e71b4738da0738e4e71b636c1ce371b60738d7239c6b900f47e381b7387b0738d8dc6c0db8d9b8367360e71ad1ce368036e39c39ce0e667330798e71ce1ce39c1b2d981d8d9b1b361399ad1acd621b9ce1b70738ce71836e39c367383666cc0e9b36366c35a1ad70d66c40
  decide +kernel

theorem part_llrlrlrlrlrrrrlrrrl : start.l.l.r.l.r.l.r.l.r.l.r.r.r.r.l.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.r.r.r.l.r.r.r.l (by decide +kernel) part_llrlrlrlrlrrrrlrrrll part_llrlrlrlrlrrrrlrrrlr

theorem part_llrlrlrlrlrrrrlrrrr : start.l.l.r.l.r.l.r.l.r.l.r.r.r.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x7378b738781b738786e39c36738036f178e371e00de38dc6c6cd81b6e1dc1ce339c606e6731b3986cb660db36366c35a06f363b0378e39c66e3036e6363669b3606d9b1b361ad803e3c1cbc51e339c6cd1ce60e7271ce70e70e41cce35c9b43c5d26d36398d0d9c9b6361b398738e70e71ce09e36c369ccb436c6d683b361d9b035a66d34d1b807678396f14396ce1b947338e71c4f1749b68d8e63901ccd36365c939b1cc58d69b26d391ab649ad2e69a34c3595a9b2e4ad0d9c6b272b646cd36365b24db1b1cc586acd94e5a59d280
  decide +kernel

theorem part_llrlrlrlrlrrrrlrrr : start.l.l.r.l.r.l.r.l.r.l.r.r.r.r.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.r.r.r.l.r.r.r (by decide +kernel) part_llrlrlrlrlrrrrlrrrl part_llrlrlrlrlrrrrlrrrr

theorem part_llrlrlrlrlrrrrlrr : start.l.l.r.l.r.l.r.l.r.l.r.r.r.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.r.r.r.l.r.r (by decide +kernel) part_llrlrlrlrlrrrrlrrl part_llrlrlrlrlrrrrlrrr

theorem part_llrlrlrlrlrrrrlr : start.l.l.r.l.r.l.r.l.r.l.r.r.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.r.r.r.l.r (by decide +kernel) part_llrlrlrlrlrrrrlrl part_llrlrlrlrlrrrrlrr

theorem part_llrlrlrlrlrrrrl : start.l.l.r.l.r.l.r.l.r.l.r.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.r.r.r.l (by decide +kernel) part_llrlrlrlrlrrrrll part_llrlrlrlrlrrrrlr

theorem part_llrlrlrlrlrrrrr : start.l.l.r.l.r.l.r.l.r.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x6b4db991b16ce9e16b48d9ccba7843435cad9b9c46d443ce39c31e71cc738e704738799a6ad90ee370dc6e0e839c0
  decide +kernel

theorem part_llrlrlrlrlrrrr : start.l.l.r.l.r.l.r.l.r.l.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.r.r.r (by decide +kernel) part_llrlrlrlrlrrrrl part_llrlrlrlrlrrrrr

theorem part_llrlrlrlrlrrr : start.l.l.r.l.r.l.r.l.r.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.r.r (by decide +kernel) part_llrlrlrlrlrrrl part_llrlrlrlrlrrrr

theorem part_llrlrlrlrlrr : start.l.l.r.l.r.l.r.l.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r.r (by decide +kernel) part_llrlrlrlrlrrl part_llrlrlrlrlrrr

theorem part_llrlrlrlrlr : start.l.l.r.l.r.l.r.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l.r (by decide +kernel) part_llrlrlrlrlrl part_llrlrlrlrlrr

theorem part_llrlrlrlrl : start.l.l.r.l.r.l.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r.l (by decide +kernel) part_llrlrlrlrll part_llrlrlrlrlr

theorem part_llrlrlrlrr : start.l.l.r.l.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1d724dd239c372e49b56c91ce0
  decide +kernel

theorem part_llrlrlrlr : start.l.l.r.l.r.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.l.r (by decide +kernel) part_llrlrlrlrl part_llrlrlrlrr

theorem part_llrlrlrl : start.l.l.r.l.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.l (by decide +kernel) part_llrlrlrll part_llrlrlrlr

theorem part_llrlrlrrlll : start.l.l.r.l.r.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x6d2cd358d69ad85ad49d2c6b342d5acc4d669ad361748d6c95d28d731ae616b34d9a6b09b368b5ac46ad9a2e93586b6635ce0b66c6cc6cd8dc9b04da7616cd366c2399b1ccd85acb66689ad4ba905ad662d3534e59a69b8ba4d8d6616b589ab668ba4752b426cd358e5d26c6cd0b59d2b3446b4cea59a6b0ba4d5acc5a0
  decide +kernel

theorem part_llrlrlrrllrlllll : start.l.l.r.l.r.l.r.r.l.l.r.l.l.l.l.l.ok := by
  apply Work.checked _ 0x6ccd63671b342d66b31356cd168d5b25a68d9b1b9346f0d8db35a26e41b51b4b34d35a6cd85d29b46b4273363666b0b5a946b34e5a69ac2e94d6a5a0
  decide +kernel

theorem part_llrlrlrrllrllllrlll : start.l.l.r.l.r.l.r.r.l.l.r.l.l.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x6e6379e0c39c6d346f0e36d49b039c6d8db06ad98e9d0e1b70d6a586b4db1ae61d4726ca1e5cc6ce60e66c733661ad4d5b340e71b3741b33668b0e9ad519b1b6637360d5acc37513a761981b33668dd4aa0
  decide +kernel

theorem part_llrlrlrrllrllllrllr : start.l.l.r.l.r.l.r.r.l.l.r.l.l.l.l.r.l.l.r.ok := by
  apply Work.checked _ 0x7b8f03e740f987e63780378db41bc1e366c733618dad621b96b4d9b0378db03ce873398e71cd831cd9a6cd840ee70f381ce68dcd0d9a73361b5a36cd01d731e39c0e71ac6e3661ad9356cd01cf1c373a0d9c6d61b3635ad0366c6c78d8da61ab64763b0daa0d6cc6ae6619d98f360d9a6b350dd441ee1f03ce1dc1b4d8d9b360e9a733603b9c37381b8d939c8d99ccd86d636cd00f3877074d8d9b0f1d1b36078e369b83c746e360d99b4cd839c6b4d366b01ce9a373a0e71b51b38d6b40d9b1b1cd8d986b51d8ec3a80733a3671d60cd6a5c8dad4a3674a8e6c73878e36706e86cce668b56d11ba93669ccd6161acd56b4d15a80
  decide +kernel

theorem part_llrlrlrrllrllllrll : start.l.l.r.l.r.l.r.r.l.l.r.l.l.l.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.l.l.r.l.l.l.l.r.l.l (by decide +kernel) part_llrlrlrrllrllllrlll part_llrlrlrrllrllllrllr

theorem part_llrlrlrrllrllllrlr : start.l.l.r.l.r.l.r.r.l.l.r.l.l.l.l.r.l.r.ok := by
  apply Work.checked _ 0x1cf9cc6e701cb973370dc6c037dc3b03d9ac739a00dee0f06fa6d81ee01d9b1ce60e9d1acd983ad8d9b06ce835b1ce61ce38e71d06ad98c6d36c3d0c39ec707b81b636c371d1b339c06d9b1b39839d1ace660739c37383671b61cd8d5cc0d99b3a1e0d6c6ce61d339c741ba403e3879e073b8786ce399d036d8dcc3d01f1c3e3d03c5cb99d8738db01bb1d874d7401b636c3b36869e31ae5351d6c6ce60dc63ad61a3d173a389ae500
  decide +kernel

theorem part_llrlrlrrllrllllrl : start.l.l.r.l.r.l.r.r.l.l.r.l.l.l.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.l.l.r.l.l.l.l.r.l (by decide +kernel) part_llrlrlrrllrllllrll part_llrlrlrrllrllllrlr

theorem part_llrlrlrrllrllllrr : start.l.l.r.l.r.l.r.r.l.l.r.l.l.l.l.r.r.ok := by
  apply Work.checked _ 0x79c3cf03e1c6d9cc6ce701b731dc1b33660379c1ecdc371cc0f8786d9d1b3a00ec7c61da6d834ed18dc666b43ad8d9b06e36a1d9b43474db0d67330e9371980f1c6db1b618dce21e783c36d8f30d66cc1b66c6074ec36669da334d6603731bcf41c1b38dc9a37871b5ad1372072db1ad839c6d1ce36874ea0f1d3a1ad4dd0c399cc738e706b9986cb662e46b9d143b398e7381cf0d98dc6cc356cc6cd39a81cb6c6d8399b4738da1d3a0738e70dc73836719b38ea0e99a6d38d87474e88e9d46763cc3a8e40d9ca9a6cd5b34568d41d8ec3969ccd60e74b1b1ab951e37435a6e86374a35a6b68ad06b520
  decide +kernel

theorem part_llrlrlrrllrllllr : start.l.l.r.l.r.l.r.r.l.l.r.l.l.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.r.l.l.r.l.l.l.l.r (by decide +kernel) part_llrlrlrrllrllllrl part_llrlrlrrllrllllrr

theorem part_llrlrlrrllrllll : start.l.l.r.l.r.l.r.r.l.l.r.l.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.l.l.r.l.l.l.l (by decide +kernel) part_llrlrlrrllrlllll part_llrlrlrrllrllllr

theorem part_llrlrlrrllrlllr : start.l.l.r.l.r.l.r.r.l.l.r.l.l.l.r.ok := by
  apply Work.checked _ 0x6e71ba1c74d69ccd84e8738e6ad66839c6e835b1ce398e71cc274d69cb440
  decide +kernel

theorem part_llrlrlrrllrlll : start.l.l.r.l.r.l.r.r.l.l.r.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.l.l.r.l.l.l (by decide +kernel) part_llrlrlrrllrllll part_llrlrlrrllrlllr

theorem part_llrlrlrrllrllrllll : start.l.l.r.l.r.l.r.r.l.l.r.l.l.r.l.l.l.l.ok := by
  apply Work.checked _ 0x1cb65ccd0e6c6cc78d8d9863b1e1d46cccd9b188e71b1ce3985ad4a6cce668b43ce3639c6c1e3c399a3c786d343a91e38d97330d9b1b1b8d8d6186e398dc730d68d99ccd14e71b1ce3616b52835a8ea569aad64ad1a9b2e99a2d5ab24d6c9748da6a6cd685d26ad928d59d2a13a7616ad989cb91b52b4763b0ea36666cd8c4e9b616ad988d99ccc5a752c16acd9aa688
  decide +kernel
