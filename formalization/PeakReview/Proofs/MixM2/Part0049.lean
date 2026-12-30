module

public import PeakReview.Proofs.MixM2.Part0048

/-! Mixed root 2, leaves 863593 through 880993 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M2

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_lrrrrlrrl : start.l.r.r.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1cd8dc371b0d9b1b360d9b1b361b3661b36366c0d9b1b386cd8d9b073636371b0d9b1b360366c7386cd8d9b06ce6366c366c6cd81ce39c366c6cd8371b1b361b36366c0366c6cd86cd8d9b06cd8d9b0d9b1b3606cd8d9b0d9b1b360d9b1b361b36366c06cd8d9b0d9b1b360d9b1b361b36366c0d9b1b361b36366c1b36366c366c6cd80366c6cd86cd86cd8d9b06ce398d9b0d9b1b360733636730d9b1b360d9a6cd86cd8d9b01b36366c366c6cd8366c6cd86cd8d9b0366c6cd86cd8d9b06cd8d9b0d9b1b3601b36366c366c6cd8366c6cd86cd8d9b0366c6cd86cd8d9b06cd8d9b0d9b1b360366c6cd86cd8d9b06cd8d9b0d9b1b3606cd8d9b0d9b1b360d9b1b361b36366c00
  decide +kernel

theorem part_lrrrrlrrr : start.l.r.r.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x6cdc366c366c6cd8366c6cd86cd86cd8d9b036c6cd86cd86cd8d9b06cd8d9b0d9b0d9b1b360366c7386cd8e706cd8d9b0d9b1b3606cd8e70d9b1b360d9b1b361b36366c0366c6cd86cd8d9b06cd8d9b0d9b1b3606cd8d9b0d9b1b360d9b1b361b36366c06cd8e70d9b1cd8366c6cd86cd8d9b0366c6cd86cd8d9b06cd8d9b0d9b1b3600d9b1b361b361b36366c1b36366c366c366c6cd81b36366c366c366c6cd8366c6cd86cd86cd8d9b01b36366c366c6cd8366c6cd86cd8d9b0366c6cd86cd8d9b06cd8d9b0d9b1b3601b36366c366c6cd8366c6cd86cd8d9b0366c6cd86cd8d9b06cd8d9b0d9b1b360366c6cd86cd8d9b06cd8d9b0d9b1b3606cd8d9b0d9b1b360d9b1b361b36366c00
  decide +kernel

theorem part_lrrrrlrr : start.l.r.r.r.r.l.r.r.ok :=
  Work.join start.l.r.r.r.r.l.r.r (by decide +kernel) part_lrrrrlrrl part_lrrrrlrrr

theorem part_lrrrrlr : start.l.r.r.r.r.l.r.ok :=
  Work.join start.l.r.r.r.r.l.r (by decide +kernel) part_lrrrrlrl part_lrrrrlrr

theorem part_lrrrrl : start.l.r.r.r.r.l.ok :=
  Work.join start.l.r.r.r.r.l (by decide +kernel) part_lrrrrll part_lrrrrlr

theorem part_lrrrrrll : start.l.r.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x6d4ae56d294
  decide +kernel

theorem part_lrrrrrlrl : start.l.r.r.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x6b4d7235a35a5ab989ad0e5b2762ec46b646ccd98b666cc4d6a0d69ad1ad35a1b662d6cd84eb16b66c2396d272ec41cb93968e5c9ae4366cd3985b3666cc26cd9b0b66cd846b98b66cc4d6cd85b366c20369b46d1b2d93686b4d72365b239d16d36c26b40e719b385b3636366c27336366c6cd82d9b1ce1b36366c11ad35cc2e66c9ccd9b046cd8d366c6c366c69b36360b6669b363446cd8d8d9b0b66c6c6d361366c6cd86cd8d9b05b36366c366c6cd823666c9b38d9b05b36364d9b1b3608d9b1a9b3635a1ad3635366c6b416cd8d4d9b1a886b692b5c96ccd9250
  decide +kernel

theorem part_lrrrrrlrr : start.l.r.r.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x6cd8e369c369b46c6b4d8366c6cd86cd8d9b06d36366c35c9ae46d3680e6c71b31b3636369b0369b46d1cb474b65b313a5b339c6c2365ce88e747334e66c16da21cada50
  decide +kernel

theorem part_lrrrrrlr : start.l.r.r.r.r.r.l.r.ok :=
  Work.join start.l.r.r.r.r.r.l.r (by decide +kernel) part_lrrrrrlrl part_lrrrrrlrr

theorem part_lrrrrrl : start.l.r.r.r.r.r.l.ok :=
  Work.join start.l.r.r.r.r.r.l (by decide +kernel) part_lrrrrrll part_lrrrrrlr

theorem part_lrrrrrr : start.l.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x6b36730d69b33670356b0d99c9b633661b0d9b1b8d873639c366c7381b3639b1b0d9b1ce1b36366c06cd8d9b1b360e66cc6cd8e71b01b63639b1b8366c7361b3639b0366c7386cd8d9b06cd8d9b0d9b1b3603969b8d8dc6c1b3364e6c6c6cd8dc00e5a6cd8dc6c1b3366366c6cd8dc072d366721b3636369c366c6d1ad360d5a86cd8d9b1b8366c7386cd8d9b0366c6cd8e6c1ccd8d9b1b3603671b361b3639c6c1b36371b0d9b1b3639c0366c6cd86cd6366c1b36366c366c6cd81b36366c35a6b46b4d68366c6cd86cd8d9ac06e38d98d9b1cd86cd8d9b0366c6e1ad9361b36366c366b46cd6800d6b1b36399cc1ab5872d36672361ad36672366c6cd86cd8dc6e036669cb64371c6e31b36370d9b1c1ad40
  decide +kernel

theorem part_lrrrrr : start.l.r.r.r.r.r.ok :=
  Work.join start.l.r.r.r.r.r (by decide +kernel) part_lrrrrrl part_lrrrrrr

theorem part_lrrrr : start.l.r.r.r.r.ok :=
  Work.join start.l.r.r.r.r (by decide +kernel) part_lrrrrl part_lrrrrr

theorem part_lrrr : start.l.r.r.r.ok :=
  Work.join start.l.r.r.r (by decide +kernel) part_lrrrl part_lrrrr

theorem part_lrr : start.l.r.r.ok :=
  Work.join start.l.r.r (by decide +kernel) part_lrrl part_lrrr

theorem part_lr : start.l.r.ok :=
  Work.join start.l.r (by decide +kernel) part_lrl part_lrr

theorem part_l : start.l.ok :=
  Work.join start.l (by decide +kernel) part_ll part_lr

theorem part_rlll : start.r.l.l.l.ok := by
  apply Work.checked _ 0x738ae7452b995b294
  decide +kernel

theorem part_rllrl : start.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1ad3671b0d9cc69b4c35a6a36a6371b87386d35b0da6b60d9b06b5366b50e6b436c6c35a6c6b4da1ab635a6d07356a39b501b3636369b61b636c1b360db1a6cc6b635b436c6d8371b80793997388db26ae710366c6c6cd86cd8d8d9b06b4d68d69cba4359ad1b35a0d6a6b46b535a1b35a366b406ccd9397499b30d99b274ba4cd981b363359b1b360d699b3635b03666c9b33506d8cd39ad946d686c3666a6b33661accd67035d3866cccd0359ac6b636c366cb1b9683c9d1d93b01ab99b1ccd0d6b4d41ccb664e5a6cc6d93c86cb936635a0d969ae635b03596b49b2d906ad9b13b18d9cc5b306acd2b550
  decide +kernel

theorem part_rllrrll : start.r.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1cd62b6666cb14
  decide +kernel

theorem part_rllrrlr : start.r.l.l.r.r.l.r.ok := by
  apply Work.checked _ 0x6d8d8d93b1b1b235a6ce62d6c46ce9c61b2da4ec761b363b05d8e366b1d82366b64d6c8c1ad35b16d88d9cb90da5b49d8e35ac760ba66d63b046cd725ad203659b336c61b2cd69c6cc0d69b1b26cb64d9b1b360b65b26cd8d9b04d96c9b2d918d9b1b1b3616cb64d9b1b3609ac86b4cd9365b26cd8d9b05b3366366c6cd826cb64bb16c91b2d9366c6cc2d9a6c9b33613655ad20762d365b20ec6c6c9ccd46cda5d23672d0e972733b1d0b674e11b35b16d883672d1b35872d366c5b88d9b4ba406cb35a6c6b4d8355b8d8d71b01d3a2d69365b346ccd985b2d98d9b09b65a2dad846ccd9366c2d9b1b36135a5b3483a745b4b926b62d9b13717388dad85adb10d9b16cd89cd8b9c46b40d96c9ad2da40
  decide +kernel

theorem part_rllrrl : start.r.l.l.r.r.l.ok :=
  Work.join start.r.l.l.r.r.l (by decide +kernel) part_rllrrll part_rllrrlr

theorem part_rllrrrl : start.r.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1ccd36c71c8ecd1b3370d99b03a761b33ccd0357472cd9cc1ba0d9b1b1b31b3636366c1b363678366c6ce0da6e86d3a686d398d9cd01e38d3b1c78e0d99b2734ce6606ccd371e1b3c0d9b1a73398d9b0399a7333640
  decide +kernel

theorem part_rllrrrr : start.r.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x6b358e71cc6d8dc36c70359ccd0f19a734d1b43666b1b4db0e70e6c6c1cd8d8d98d6c6cd86b06ccd635a0d9b1b361b3639b06cd8d9b0d9b1b3606cd8d98d9b1b30d9b1b361b36366c06d8dc371c366c7361cd8db036671b3386cd8d98d9b1b301b3636c366c6d8366c6cd86b636c0d9b1b31b35a36686cd8d9b0d9ad1b3603c71b26d8d8e7186cce36670d9b1b31b3636601b36366c366c6cd835b1ad86d36c0d9b1b361b36366c1b36366c366c6cd80d9b1b361b36366c1ad368d9b435b46cd81b36366c366c6cd8366c6cd86cd8d9b00d6c6b61b63b074e8e9c1b36366c366c6cd8366c6cd86cd8d9b01b639c366369cc6c8d9b1b361b36366c1b36366c366c6cd800
  decide +kernel

theorem part_rllrrr : start.r.l.l.r.r.r.ok :=
  Work.join start.r.l.l.r.r.r (by decide +kernel) part_rllrrrl part_rllrrrr

theorem part_rllrr : start.r.l.l.r.r.ok :=
  Work.join start.r.l.l.r.r (by decide +kernel) part_rllrrl part_rllrrr

theorem part_rllr : start.r.l.l.r.ok :=
  Work.join start.r.l.l.r (by decide +kernel) part_rllrl part_rllrr

theorem part_rll : start.r.l.l.ok :=
  Work.join start.r.l.l (by decide +kernel) part_rlll part_rllr

theorem part_rlrlll : start.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x7538d99b31b363366c61b3366366c6c9b363075b0eb81b33663666cc39c1ccd86ccd98d9a6a6cd8c3666cc6b34d69835b1ad0d99b31b33661cc360e9b34d6c6b616b26b2c3669b34b4d580e6b4ad8735a561d9a6cd0366ccd98da6cc3666c6cd8359a8d99ac6b361b0b66c7361b3706ad1b3639c3611ad35a6acd61a1b5a54dad2a3ad3503cca7650
  decide +kernel

theorem part_rlrllrlll : start.r.l.r.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x6ab2cd95a99ab36a5351635356a59a6cd169a8
  decide +kernel

theorem part_rlrllrllrl : start.r.l.r.l.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x74e8e9d0
  decide +kernel

theorem part_rlrllrllrrl : start.r.l.r.l.l.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x7e13e661f8f360f079981fa072cd9b1b0d9cc6b439c7380de3d0f81f2d60f35a43ea0f99c1f1a78c73353c686b4e81e671b3874c87e338d683d8d66b440e6671d333a603d1f8eb2275603c716c75a359b36236636c730da86ab2d695ab447338b666c4d1e38b56a3553ac5a0f616ccc72d87b38669ad26cd43b0e47d186b4ad351ab2752ccf3257592c3274cea991ab50
  decide +kernel

theorem part_rlrllrllrrr : start.r.l.r.l.l.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x77771c1b996cd81c0bd8cd66c8e99cc1e3c3c66c78e2f27a1365c8763b0d8e78e26ad901d9a6cd0e99b2b669b207d0b569a9b343e27b1e1d3b01e71c3ad1ce335a07e30f6681ad2d5a934d64d5acd89ac6b483b16763c3636665b336626b0ec6732b4307b1c7351d38e60ecd366835ab4d4d9a1d8b6037671b06e1734d8d5aad49399aa0
  decide +kernel

theorem part_rlrllrllrr : start.r.l.r.l.l.r.l.l.r.r.ok :=
  Work.join start.r.l.r.l.l.r.l.l.r.r (by decide +kernel) part_rlrllrllrrl part_rlrllrllrrr

theorem part_rlrllrllr : start.r.l.r.l.l.r.l.l.r.ok :=
  Work.join start.r.l.r.l.l.r.l.l.r (by decide +kernel) part_rlrllrllrl part_rlrllrllrr

theorem part_rlrllrll : start.r.l.r.l.l.r.l.l.ok :=
  Work.join start.r.l.r.l.l.r.l.l (by decide +kernel) part_rlrllrlll part_rlrllrllr

theorem part_rlrllrlrl : start.r.l.r.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1d66a3b0e98ccda9b1936b4d8d69b41ccd8cda1ae3670ec763b035d873b035a6b46b4d683b19d8d91ccd9b3621d8e3b1ac367341c1d5b239c53b1d873878e1ad46cd6b48d9b6436c6d821d69a6b0eb0f456cd8d68d69ad0763b0e63c70d683ad1ad5ac1cd9b1c905b36a36d0d9b0b66b1b26b344d996ad26b6366c2da46cb64d6a5a1b59366c5ab662369ad2d905ab4d4d96729ad08d9a6cc5b26b3658d68d9b2c6b42e439c56cd29b356b48d9b6436c6c2d59b2c6b51b64da369a11ccad9b46d86cd84d5ab5208e6a6c7326cd8e4cd9b1c9b36366c139c65ab523b1ce326d505ad2ad4da9b515a6ad4b3508ecd35a6c1ad66b41d66c38758ec3a706c6cd8cd8da6c6c939c56aa399b09ccd8ad59a50
  decide +kernel

theorem part_rlrllrlrr : start.r.l.r.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x6fe60cef30e9d683d1e83b361e71b81e66c6ce60e71b4e0763cce703ccc75a6b400fb30f5831ba71b1e38759b4366c731369ad23ac6d1cd403f987ac187e38c03a7e38c6b669cc6ad35369b01e718f1c66b4d5a81f38c3d600f47a0
  decide +kernel

theorem part_rlrllrlr : start.r.l.r.l.l.r.l.r.ok :=
  Work.join start.r.l.r.l.l.r.l.r (by decide +kernel) part_rlrllrlrl part_rlrllrlrr

theorem part_rlrllrl : start.r.l.r.l.l.r.l.ok :=
  Work.join start.r.l.r.l.l.r.l (by decide +kernel) part_rlrllrll part_rlrllrlr

theorem part_rlrllrrll : start.r.l.r.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1b6359b0dd0e9d870d967638b6436699b31cd61ab63666c39d81b9937320b6b46cb9369b04dc5c9d3b342e4dd161d8d6c363744ecd8766c16ea275a3b342e4173ab423ad1e86c7669acd86ce0756a33b2d41ccd8e67386dc1cab35c5635ab0d0eb651e1b1ce3636569b1b32b366c696a86b4e806cd3366365a9b34c1ad2e90d99b26ccd986b35366b0731b3364d99a3616cdc34d8e69b1b09ad8d9b0e9ad83b1d86e83b1d85d3a2766c3b360ba9d684359b1b331ad8d661b58d6b0ec6d81b3b1d85d8ec20b95b2ce51d358e371366cb411d66b0eab6668398ecd3665a9b0d69ad03b34d91d8765a8366c746ce835a5ad5620
  decide +kernel

theorem part_rlrllrrlrll : start.r.l.r.l.l.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x7670d8e9c374756cd0726e3b36366c366c6cd80dd1d99b3600d9e8679c6c6ce03cf509e83b36366c1d9b1b4d6c86cd8d9b501d9b1b360ecd8d69a366c6d93601eb4c747589d69b1a3a3b36358741b34e67316cb589cc0766c6c8ecd8d90f538b9903669ac5ac9acb1b32d3586cd8d68d9b1ad0b59b1b34d84d69ac6cd8d685ad8da23671b25ad26cd3662d640
  decide +kernel

theorem part_rlrllrrlrlr : start.r.l.r.l.l.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x1b3364d99b30d99b26ccd983acd1d60d99b26ccd91d383668d99b26ccd986ccd93666cc1d8e86ccd93666c8d84d9b1b1b36361b3636366c6c1b3636366c6c3669ad1b34d681d66b0f466d0eb47ce1e703b9c7380d81b3636366c6366c6c6cd8c366c6c6cd8d86cd8d6c8d9b1adc40eac75875a3b9c19b01b3986cd8d8d9b1b0d66c6ccd8366d1acd686d8d6b03b1d86c763b0c766c3b360bb361d9b04366c6c6cd8c6cd36366c61b335a3669ad435ad1b35a074e3b1d86763b0830
  decide +kernel

theorem part_rlrllrrlrl : start.r.l.r.l.l.r.r.l.r.l.ok :=
  Work.join start.r.l.r.l.l.r.r.l.r.l (by decide +kernel) part_rlrllrrlrll part_rlrllrrlrlr

theorem part_rlrllrrlrrll : start.r.l.r.l.l.r.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1acd8d6c359ac6b60b5a69ad8e13669ac6cd8d9b05ad635b08e5c969b3364b50d9b1ad1b363685b36335b126cd8d9b0d9b1ad0b66c6c6cd8e11acd9725a0
  decide +kernel

theorem part_rlrllrrlrrlrl : start.r.l.r.l.l.r.r.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1d9b1b360ecd8d9b0d9b1b3603b34d9a1d9a6c9b3636603d33a4e9c764e0d9a6b65b13603b36364766c6c87a9c5b20ecd8d9b0d9b1b360766c6cd1b36366c07659b34d43b541bd869ce366c6cd8274d4db3461d9ce0b66c6cd86cd8d9b04ece7066ce366c366c6cd821b39c366c2d9b1ad86cc4d6c6b616cd366c366c239c6e1b316b4e29ce39c371b0b66c6b61c901d9b1b361b36366c0ecd8d9cb0d9b1b9365b203b36366366c6cd81d99a9b3635980e76718e8ecda34743b39c1a9b36366c6cd831e6369c636cd1a8366c5b2d89b1ce39c39c6e0b66c6cd86d384e67387339c16cd366c35a6b4200
  decide +kernel

theorem part_rlrllrrlrrlrr : start.r.l.r.l.l.r.r.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x76367439c3b1e70756cd81e89d8e3b8d83b36366c366c6cd80ec79c7381d9a6cd366c00dd87ac19ec6c6c73360373cc3d90c7ca0f26cb6cd81d9c3671b07cd8e7036d9b1ce01b3c70ecd8d9b0d9b1ad03675b0ec1d9b1b361b36366c039c7386c75b1b4686e70d8ecd8d9b0d6c6d00733636730f1c399da6c0dd66c1d9a6b4d680e71ce1b1b3a1b3639c3636766c03b368db26ab5a4366d1b36a81d9cb1b2e4d9686cdc5b2365b26b4b6900766c3663b1c3a72db360764d6c0e6766c3b0766c6cd86cd8d9b01ceb360ecd366c06ce63b36366c366c6cd80d9cc766c6cd86cd8d9b0037475b341c9b3639b0e39d69ac0dd1d66ccd01eb1cc6c6e360ecd6c8da9ab66c4366d46cda800
  decide +kernel

theorem part_rlrllrrlrrlr : start.r.l.r.l.l.r.r.l.r.r.l.r.ok :=
  Work.join start.r.l.r.l.l.r.r.l.r.r.l.r (by decide +kernel) part_rlrllrrlrrlrl part_rlrllrrlrrlrr

theorem part_rlrllrrlrrl : start.r.l.r.l.l.r.r.l.r.r.l.ok :=
  Work.join start.r.l.r.l.l.r.r.l.r.r.l (by decide +kernel) part_rlrllrrlrrll part_rlrllrrlrrlr

theorem part_rlrllrrlrrrl : start.r.l.r.l.l.r.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1b3636366c6c366c6c6cd8d83669b1b36361acd8d66c0ecd8763bc0d8763ce1ec76060d9b1b1b36361b3636366c6c1b3636366c6c359b1b33681d66b0eec1f606c3b47ce1e703e70f380e035b0d66c6b361d8d6c1b635b0e9d81d9b0ecd833b361d9b04ecd8766c17668ecd821b34d8d9a6c366c6b360d6c6b61d8db03b361d9b06766c3b3609d9b0ecd82ecd8766c104
  decide +kernel

theorem part_rlrllrrlrrrr : start.r.l.r.l.l.r.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x6cd8d8d9b1b0d9b1b1b36360d9b1b1b36361b3636366c6c0eb36359a1b669b30766c6cd839c6cd80d9b19b31b3633661b3636366c6c366c6c6cd8d81d99a3acd60eb46b66c0366c366c6c6cd8d86cd8d8d9b1b06cd8d8d9b1b0d66c6cd3606cda8d93b1d871d8ec21b363366366c66cc366c6c6cd8d86cd36366c6c0eb1d3361ce6604
  decide +kernel

theorem part_rlrllrrlrrr : start.r.l.r.l.l.r.r.l.r.r.r.ok :=
  Work.join start.r.l.r.l.l.r.r.l.r.r.r (by decide +kernel) part_rlrllrrlrrrl part_rlrllrrlrrrr

theorem part_rlrllrrlrr : start.r.l.r.l.l.r.r.l.r.r.ok :=
  Work.join start.r.l.r.l.l.r.r.l.r.r (by decide +kernel) part_rlrllrrlrrl part_rlrllrrlrrr

theorem part_rlrllrrlr : start.r.l.r.l.l.r.r.l.r.ok :=
  Work.join start.r.l.r.l.l.r.r.l.r (by decide +kernel) part_rlrllrrlrl part_rlrllrrlrr

theorem part_rlrllrrl : start.r.l.r.l.l.r.r.l.ok :=
  Work.join start.r.l.r.l.l.r.r.l (by decide +kernel) part_rlrllrrll part_rlrllrrlr

theorem part_rlrllrrr : start.r.l.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x1d33666c9b33661b3364d99b3076668eb341b2b6526b46ccd93666cc3666c9b33660eb1c3656ca48ed9a6b44d53636a66c0ea6756a0d9acd4d66cc399b836365692d96c6a91d691b3aa0
  decide +kernel

theorem part_rlrllrr : start.r.l.r.l.l.r.r.ok :=
  Work.join start.r.l.r.l.l.r.r (by decide +kernel) part_rlrllrrl part_rlrllrrr

theorem part_rlrllr : start.r.l.r.l.l.r.ok :=
  Work.join start.r.l.r.l.l.r (by decide +kernel) part_rlrllrl part_rlrllrr

theorem part_rlrll : start.r.l.r.l.l.ok :=
  Work.join start.r.l.r.l.l (by decide +kernel) part_rlrlll part_rlrllr

theorem part_rlrlrl : start.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x74eb0f334733671cc0eb3668d9a72e93580dd1d3ac1d6b03cb1d61b66c35ccd83a4db1b1b3836c786d8db06ccd98d9b19b36307663acd681e33666c3a741b4e36701d9a6b98d66cd0b59ac4da586cd359b346b35a16b49ad2c074eb0e9d2b583b34d9a03a76615eb1d850
  decide +kernel
